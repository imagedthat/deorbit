import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Deorbit: Trusted Statement Definitions (`Statements.lean`)

Bringing "galactic" lattice algorithms closer back to earth.
Imports Mathlib alone (matching Anthropic's `formal-math` / Palomar `Challenge` convention)
so any reader or `leanprover/comparator` run inspects pure Mathlib definitions.
-/

namespace Statements

open Matrix

/-- The quadratic orthogonality map `Φ_G(A) = Aᵀ + A + 2 Aᵀ G A` governing `I + 2 A G ∈ O_κ(G)`. -/
def phiOrth {r : ℕ} (G A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  Aᵀ + A + (2 : ℤ) • (Aᵀ * G * A)

/-- Composition law in `A`-coordinates: `(I + 2 A₁ G)(I + 2 A₂ G) = I + 2 (mulOrthParam G A₁ A₂) G`. -/
def mulOrthParam {r : ℕ} (G A₁ A₂ : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  A₁ + A₂ + (2 : ℤ) • (A₁ * G * A₂)

/-- Generalized level-`j` orthogonality map `Φ_{G,j}(A) = Aᵀ + A + 2^j Aᵀ G A`. -/
def phiOrthLevel {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (j : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) ℤ :=
  Aᵀ + A + ((2 : ℤ) ^ j) • (Aᵀ * G * A)

end Statements
