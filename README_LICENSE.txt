Full license texts of the components bundled with the Lossless Video Toolkit exe.
(The program's own license is the LICENSE file in the parent folder.)

Python-LICENSE.txt                     Python Software Foundation License (CPython runtime and standard library)
Python-incorporated-software-licenses  Licenses of software incorporated into Python (expat, zlib, bzip2, libmpdec, ...)
Tcl-LICENSE.txt, Tk-LICENSE.txt        Tcl/Tk (used by tkinter, the graphical interface)
OpenSSL-LICENSE.txt                    OpenSSL 3 (Apache License 2.0) - bundled by Python's hashlib support
libffi-LICENSE.txt                     libffi (MIT) - bundled by Python's ctypes support
PyInstaller-COPYING.txt                PyInstaller (GPL-2.0 with the bootloader exception that allows
                                       bundling programs under any license)
zlib-ng-LICENSE.txt                    zlib-ng (zlib License) - used by Python's zlib module (zlib1.dll)
XZ-LICENSE.txt                         XZ Utils / liblzma (0BSD) - used by Python's lzma module
Unicode-LICENSE.txt                    Unicode License v3 (Unicode data used by Python's unicodedata module)
Pillow-LICENSE.txt                     Pillow (MIT-CMU) and the libraries bundled in the Pillow wheel

Sources of the reference texts: the official repositories of CPython 3.14, Tcl, Tk, OpenSSL, libffi,
PyInstaller, zlib-ng and XZ Utils
(the Unicode text: unicode.org). build_exe.bat replaces the Python and Pillow files with the ones that belong to the exact
installation used for the build.
