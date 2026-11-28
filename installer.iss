#define AppName "TubeVault"
#define AppVer "5.5.6"
[Setup]
AppId={{7C1B7A52-6E0B-4B63-9A1D-5A7E2F0C1B01}
AppName={#AppName}
AppVersion={#AppVer}
AppPublisher=TubeVault
DefaultDirName={localappdata}\Programs\TubeVault
DefaultGroupName=TubeVault
PrivilegesRequired=lowest
OutputDir=dist
OutputBaseFilename=TubeVault-Setup-{#AppVer}
SetupIconFile=tubevault.ico
UninstallDisplayIcon={app}\tubevault.ico
Compression=lzma2
SolidCompression=yes
WizardStyle=modern
DisableProgramGroupPage=yes
[Tasks]
Name: "desktopicon"; Description: "Create a desktop shortcut"; Flags: checkedonce
[Files]
Source: "build\app\*"; DestDir: "{app}"; Flags: recursesubdirs createallsubdirs ignoreversion
[Icons]
Name: "{autoprograms}\TubeVault"; Filename: "{app}\python\pythonw.exe"; Parameters: """{app}\launcher.pyw"""; WorkingDir: "{app}"; IconFilename: "{app}\tubevault.ico"
Name: "{autodesktop}\TubeVault"; Filename: "{app}\python\pythonw.exe"; Parameters: """{app}\launcher.pyw"""; WorkingDir: "{app}"; IconFilename: "{app}\tubevault.ico"; Tasks: desktopicon
[Run]
Filename: "{app}\python\pythonw.exe"; Parameters: """{app}\launcher.pyw"""; WorkingDir: "{app}"; Description: "Launch TubeVault"; Flags: nowait postinstall skipifsilent
