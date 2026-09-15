// --- BLE State Machine ---
var state = 0;
var connectionId;
var charId = 1;
var registered = 0;

// Little-Endian conversions of the Tymewear UUIDs
var srvUuid = [0x90, 0xDC, 0x9C, 0x81, 0xFF, 0xFE, 0x51, 0xA1, 0xE5, 0x11, 0xB5, 0x30, 0x00, 0x00, 0xB5, 0x40];
var charUuid = [0x90, 0xDC, 0x9C, 0x81, 0xFF, 0xFE, 0x51, 0xA1, 0xE5, 0x11, 0xB5, 0x30, 0x04, 0x00, 0xB5, 0x40];
var searchParam = [0x07, 0x90, 0xDC, 0x9C, 0x81, 0xFF, 0xFE, 0x51, 0xA1, 0xE5, 0x11, 0xB5, 0x30, 0x00, 0x00, 0xB5, 0x40];

// --- Data Buffers ---
var prevTimestamp40ms = -1;
var currentTemplate = "avg";

// Expected device id and helpers for name-based filtering
var DEFAULT_DEVICE_ID = 'XXXX';
var expectedDeviceId = DEFAULT_DEVICE_ID;
var deviceNamePrefix = 'TYME-';

var current_brpm = 0, current_ve = 0, current_tv = 0, current_zone = 0;
var current_brpm_avg = 0, current_ve_avg = 0, current_tv_avg = 0, current_zone_avg = 0;

var historyVE = [];
var historyBRPM = [];
var historyTV = [];
var historyZone = [];

// Thresholds & Constants
var END = 100, VT1 = 120, VT2 = 140, VO2MAX = 160;
var smoothing = 15; // seconds for averaging
var TV_CALIBRATION = 0.01;
var TICK_SECONDS = 0.040;
var MIN_BREATH_RATE = 4.0;

// --- Custom Helper Functions (Using safe 'var' syntax) ---

var calculateVeZoneDecimal = function(ve) {
    if (ve <= 0.0) return 0.0;
    if (ve < END) return 1.0 + (ve / END);
    if (ve < VT1) return 2.0 + ((ve - END) / (VT1 - END));
    if (ve < VT2) return 3.0 + ((ve - VT1) / (VT2 - VT1));
    if (ve < VO2MAX) return 4.0 + ((ve - VT2) / (VO2MAX - VT2));
    return Math.min(5.9, 5.0 + ((ve - VO2MAX) / 50.0));
};

var calculateAvg = function(arr) {
    if (arr.length === 0) return 0;
    var sum = 0;
    for (var i = 0; i < arr.length; i++) { sum += arr[i]; }
    return sum / arr.length;
};

var parseBreathingPacket = function(dataBytes) {
    if (dataBytes[0] !== 0x01) return;

    var uint8Arr = new Uint8Array(17);
    for (var i = 0; i < 17; i++) {
        uint8Arr[i] = dataBytes[i];
    }
    var dataView = new DataView(uint8Arr.buffer);

    var timestamp = dataView.getUint32(1, true);
    var inhaleDuration = dataView.getUint16(5, true);
    var exhaleDuration = dataView.getUint16(7, true);
    var tvRaw = dataView.getUint16(9, true);

    if (inhaleDuration === 0 && exhaleDuration === 0) return;

    var breathRate = 0;

    if (prevTimestamp40ms >= 0 && timestamp > prevTimestamp40ms) {
        var deltaTicks = timestamp - prevTimestamp40ms;
        var deltaSeconds = deltaTicks * TICK_SECONDS;
        var tsBr = 60.0 / deltaSeconds;

        if (tsBr >= MIN_BREATH_RATE) {
            breathRate = tsBr;
        } else {
            var totalRaw = inhaleDuration + exhaleDuration;
            if (totalRaw > 0) breathRate = 6000.0 / totalRaw;
        }
    } else {
        var totalRawInit = inhaleDuration + exhaleDuration;
        if (totalRawInit > 0) breathRate = 6000.0 / totalRawInit;
    }

    prevTimestamp40ms = timestamp;
    if (breathRate <= 0) return;

    var tvLiters = tvRaw * TV_CALIBRATION;
    var minuteVolume = breathRate * tvLiters;
    var veZone = calculateVeZoneDecimal(minuteVolume);

    if (breathRate > 90 || minuteVolume > 250) return;

    current_brpm = breathRate;
    current_tv = tvLiters;
    current_ve = minuteVolume;
    current_zone = veZone;
};

// --- App System Functions (Allowed to use standard syntax) ---

var loadExpectedDeviceId = function() {
    try {
        var id = localStorage.getItem('device_id');
        if (id) {expectedDeviceId = id;}
        else {expectedDeviceId = DEFAULT_DEVICE_ID;}
    } catch (e) {
        // ignore and keep default
        expectedDeviceId = DEFAULT_DEVICE_ID;
    }
};

var loadSettings = function() {
    // Load from localStorage; fall back to hardcoded defaults
    try {
        var uEnd = localStorage.getItem('end');
        if (uEnd !== null) END = parseFloat(uEnd);

        var uVT1 = localStorage.getItem('vt1');
        if (uVT1 !== null) VT1 = parseFloat(uVT1);

        var uVT2 = localStorage.getItem('vt2');
        if (uVT2 !== null) VT2 = parseFloat(uVT2);

        var uVo2 = localStorage.getItem('vo2max');
        if (uVo2 !== null) VO2MAX = parseFloat(uVo2);

        var uSmoothing = localStorage.getItem('smoothing');
        if (uSmoothing !== null) smoothing = parseInt(uSmoothing);

    } catch (e) {
        // ignore and keep defaults
    }
};

function onLoad() {
    prevTimestamp40ms = -1;
    
    // Load settings and expected device id from localStorage
    loadSettings();
    loadExpectedDeviceId();
}

function getUserInterface() {
    return { template: currentTemplate };
}

// --- BLE Connection Logic ---

var asciiToBytes = function(s) {
    var out = [];
    for (var i = 0; i < s.length; i++) out.push(s.charCodeAt(i) & 0xFF);
    return out;
};

var buildNameSearchParams = function(deviceId) {
    if (!deviceId) return null;
    try {
        var name = deviceNamePrefix + deviceId;
        var bytes = asciiToBytes(name);
        // 9 = Complete local name, 8 = Short local name
        var pComplete = [9].concat(bytes);
        var pShort = [8].concat(bytes);
        return { p1: pComplete, p2: pShort };
    } catch (e) { return null; }
};

var connecting = false;

var connect = function () {
    if (connecting) return;

    var p1 = searchParam;
    var p2 = searchParam;

    if (expectedDeviceId && expectedDeviceId !== DEFAULT_DEVICE_ID) {
        var sp = buildNameSearchParams(expectedDeviceId);
        if (sp) {
            p1 = sp.p1;
            p2 = sp.p2;
        }
    }

    connecting = true;
    connectionId = appConn.connect(
        1,
        bleEventHandler,
        p1,
        p2
    );
};

var regCharacteristic = function () {
    appConn.regUuid(connectionId, charId, srvUuid, charUuid);
};

var enableNotif = function () {
    appConn.enaCharNotf(connectionId, charId);
};

function evaluate(input, output) {
    switch (state) {
        case 0:
            connect();
            state = 99;
            break;
        case 1:
            if (!registered) {
                regCharacteristic();
                state = 99;
            } else {
                state = 2;
            }
            break;
        case 2:
            enableNotif();
            state = 99;
            break;
        case 3:
            output.con = 1;
            state = 4;
            break;
        case 4:
            output.con = 1;
            break;
    }

    if (state >= 3) {
        // Push current values to history (smoothing seconds = smoothing samples)
        historyVE.push(current_ve);
        historyBRPM.push(current_brpm);
        historyTV.push(current_tv);
        historyZone.push(current_zone);

        // Keep only the last smoothing samples
        if (historyVE.length > smoothing) {
            historyVE.shift();
            historyBRPM.shift();
            historyTV.shift();
            historyZone.shift();
        }

        // Calculate averages
        current_ve_avg = calculateAvg(historyVE);
        current_brpm_avg = calculateAvg(historyBRPM);
        current_tv_avg = calculateAvg(historyTV);
        current_zone_avg = calculateAvg(historyZone);

        // Push to output
        output.tyme_breath_rate = current_brpm;
        output.tyme_minute_volume = current_ve;
        output.tyme_tidal_volume = current_tv;
        output.tyme_ve_zone = current_zone;
        output.brpm_av = current_brpm_avg;
        output.ve_av = current_ve_avg;
        output.tv_av = current_tv_avg;
        output.zone_av = current_zone_avg;
    } else {
        output.con = 0;
    }
}

// --- Event Routing ---

var bleEventHandler = function (cid, eventId, data) {
    if (connectionId !== undefined && cid !== connectionId) return;

    switch (eventId) {
        case 100: // connected
            connecting = false;
            state = 1;
            break;

        case 101: // disconnected
            connecting = false;
            registered = 0;
            connectionId = undefined;
            prevTimestamp40ms = -1;
            state = 0; // evaluate() will try connect again
            break;

        case 107:
            registered = 1;
            state = 2;
            break;

        case 109:
            state = 3;
            break;

        case 106:
            if (data && data.length >= 17) {
                parseBreathingPacket(data);
            }
            break;
    }
};