import Clever.Syntax.Token
import Clever.Syntax.AST
import Clever.Syntax.Lexer
import Clever.Syntax.Parser
import Clever.Core.Types
import Clever.Core.Core
import Clever.Core.Elab
import Clever.Core.Ownership
import Clever.Flow.IR
import Clever.Flow.Lower
import Clever.Flow.Legalize
import Clever.Flow.Optimize
import Clever.Flow.Interp
import Clever.Backend.C
import Clever.Backend.Wasm
import Clever.Backend.LeanKeywords
import Clever.Backend.LeanModel
import Clever.Backend.WGSL
import Clever.Driver

/-! # Clever Zero compiler — library root (imports every module). -/
