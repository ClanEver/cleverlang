import Clever.Backend.WasmPasses.Stackify
import Clever.Backend.WasmPasses.Coalesce

/-!
# Clever.Backend.WasmPasses — the Wasm-to-Wasm passes of the direct emitter

Stackification (`WasmPasses/Stackify.lean`) and local coalescing (`WasmPasses/Coalesce.lean`),
steps 2 and 3 of `Clever/Backend/WasmDirect.lean`, over the syntax of
`Clever/Backend/WasmSem.lean`. Each is a file of its own so that its proof
(`Clever/Backend/WasmProofs/`) depends on nothing else of the emitter.
-/
