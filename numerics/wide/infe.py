import os
os.environ.update(YSX='1',NODE='-1',T0=os.environ.get('T0','.0013'),ACCQ='1',SM='1',SPHF='1',CRUF='2',NP='1')
import sys,pickle,numpy as np
import fyo
from fyo import *
q=pickle.load(open(sys.argv[1],'rb'));mkworld(q['v']);x=q['x'].copy();om=q['om'];tot=np.zeros(WW.ng) if WW is not None else None
