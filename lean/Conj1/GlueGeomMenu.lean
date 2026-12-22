import Mathlib
import Conj1.Model

/-! Seven concrete plugin names and their original/wedge axes and rays.
This small interface is independent of the large local gadget proofs. -/

namespace Conj1
namespace GlueGeom
inductive PluginKind
  | rootZX | rootZY | rootYX | rootYZ | bridgeXY | bridgeXZ | bridgeYZ
  deriving DecidableEq, Fintype

def PluginKind.firstAxis : PluginKind → Axis
  | .rootZX | .rootZY | .bridgeYZ => .z
  | .rootYX | .rootYZ => .y
  | .bridgeXY | .bridgeXZ => .x

def PluginKind.secondAxis : PluginKind → Axis
  | .rootZX | .rootYX => .x
  | .rootZY | .bridgeXY | .bridgeYZ => .y
  | .rootYZ | .bridgeXZ => .z

def PluginKind.firstFree : PluginKind → Dir
  | .rootZX | .rootZY => .posZ
  | .rootYX | .rootYZ | .bridgeXY | .bridgeXZ => .posY
  | .bridgeYZ => .negX

def PluginKind.wedgeFree : PluginKind → Dir
  | .rootZX | .rootYX | .bridgeXY | .bridgeXZ => .posX
  | .rootZY | .bridgeYZ => .posY
  | .rootYZ => .posZ

def PluginKind.wedgeAxis : PluginKind → Axis
  | .rootZX | .rootZY | .bridgeXY => .z
  | .rootYX | .rootYZ | .bridgeXZ => .y
  | .bridgeYZ => .x


end GlueGeom
end Conj1

