"""Explicit backend selection. Never substitute Python in a native benchmark."""
from importlib import import_module
from pathlib import Path
import sys

from engine import Analysis


def engine_for(backend):
    if backend == "python":
        return Analysis
    if backend != "native":
        raise ValueError("unknown engine: "+backend)
    # Extension suffixes restrict loading to the running interpreter ABI.
    directory = str(Path(__file__).resolve().parent/"build")
    if directory not in sys.path:
        sys.path.insert(0,directory)
    try:
        return import_module("leesa_native").NativeAnalysis
    except ImportError as err:
        raise RuntimeError("native backend unavailable; run make native for this Python: "+str(err)) from err
