"""Build the public PDF from a standalone arXiv source archive."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

paper = Path(__file__).resolve().parents[1] / "paper"
source = (paper / "main.tex").read_bytes()
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    archive = work / "arxiv-source.zip"
    with zipfile.ZipFile(archive, "w") as z:
        info = zipfile.ZipInfo("main.tex", (2026, 12, 14, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        z.writestr(info, source, compress_type=zipfile.ZIP_DEFLATED)
    build = work / "build"
    with zipfile.ZipFile(archive) as z:
        z.extractall(build)
    for _ in range(3):
        res = subprocess.run(["pdflatex", "-no-shell-escape", "-halt-on-error",
                              "-interaction=nonstopmode", "main.tex"],
                             cwd=build, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if res.returncode:
            raise SystemExit(res.stdout.decode(errors="replace")[-3500:])
    log = (build / "main.log").read_text(errors="replace")
    issues = re.findall(r"^.*(?:Warning:|Overfull|Missing character:).*$", log, re.M)
    if issues:
        raise SystemExit("\n".join(issues))
    shutil.copyfile(build / "main.pdf", paper / "main.pdf")
    shutil.copyfile(archive, paper / archive.name)
    print(re.search(r"Output written on main.pdf.*", log).group())
