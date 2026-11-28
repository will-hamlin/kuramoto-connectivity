param([string]$Lake = 'lake')

$ErrorActionPreference = 'Stop'
$projectRoot = Split-Path -Parent $PSScriptRoot
$formalRoot = Join-Path $projectRoot 'formal'
$reportRoot = Join-Path $formalRoot 'verification'
New-Item -ItemType Directory -Force -Path $reportRoot | Out-Null
$lakeCommand = (Get-Command $Lake -ErrorAction Stop).Source

Push-Location $formalRoot
try {
    & $lakeCommand env lean --version | Tee-Object -FilePath (Join-Path $reportRoot 'toolchain.txt')
    if ($LASTEXITCODE -ne 0) { throw 'Lean toolchain check failed.' }
    & $lakeCommand build 2>&1 | Tee-Object -FilePath (Join-Path $reportRoot 'build.log')
    if ($LASTEXITCODE -ne 0) { throw 'Lean library build failed.' }
    & $lakeCommand env lean Audit.lean 2>&1 | Tee-Object -FilePath (Join-Path $reportRoot 'axioms.log')
    if ($LASTEXITCODE -ne 0) { throw 'Lean axiom audit failed.' }

    $sourceFiles = @(
        Get-Item Kuramoto.lean, Audit.lean, lakefile.toml, lake-manifest.json, lean-toolchain
        Get-ChildItem -LiteralPath (Join-Path $formalRoot 'Kuramoto') -Filter '*.lean' -File
    )
    $hashes = foreach ($sourceFile in $sourceFiles | Sort-Object FullName) {
        [ordered]@{
            path = [System.IO.Path]::GetRelativePath($formalRoot, $sourceFile.FullName).Replace('\', '/')
            sha256 = (Get-FileHash -LiteralPath $sourceFile.FullName -Algorithm SHA256).Hash.ToLowerInvariant()
        }
    }
    $hashes | ConvertTo-Json -Depth 5 | Set-Content -LiteralPath (Join-Path $reportRoot 'source-hashes.json')
} finally {
    Pop-Location
}
