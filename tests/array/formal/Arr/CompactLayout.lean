import Adder.Reserve
import Adder.Gen

open Adder Adder.Kernel Adder.Kernel.WordCopy
namespace Arr.CompactArtifact
set_option maxRecDepth 8192

def code := bytesOf 237 0x6060600435600f165f60051b915f80825260051b90602001905f1982398092015f90928284936100d2565b80820382038060051b958180825260051b90602001905f198239808701955f105f60051b9360405294830190940251600101815f109285018302920290915285825083509093506020830360208601806100855750506100a2565b810181830390915b8051828201526020018083141561008d575050505b6020017fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff60405101948101925091935b8061002a57508260051b8220925f525050602052505060405ff3
abbrev ctx : Ctx := ⟨.nil,0,(Gen.tableOf code).1,237,code,[]⟩
theorem checked : CtxOk [] ctx := ⟨by decide +kernel, by decide +kernel⟩
theorem reserveAt14 : Rom.trace ctx reserveCode 14 = some 29 := by decide +kernel
theorem reserveAt54 : Rom.trace ctx reserveCode 54 = some 69 := by decide +kernel
theorem transferAt122 : Snapshot.check ctx 122 = true := by decide +kernel

end Arr.CompactArtifact
