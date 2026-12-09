import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse

/- The spectral definitions follow TrureTuring's AlbrightKemenyEdgeDerivativeRefutation
   at 150fa8326d7ceb83d193426db10090878718f520. -/

open Matrix
open scoped BigOperators

/-- Add weight t to both adjacency entries of the unordered pair {a,b}. -/
noncomputable def AlbrightKemenyMinimum.paramAdj {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ + t • (Matrix.single a b 1 + Matrix.single b a 1)

/-- The degree at each vertex is the row sum of the perturbed adjacency matrix. -/
noncomputable def AlbrightKemenyMinimum.normLap {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i j => A i j / (Real.sqrt (∑ k, A i k) * Real.sqrt (∑ k, A j k))

/-- Sum the reciprocals of the nonzero normalized-Laplacian eigenvalues with multiplicity. -/
noncomputable def AlbrightKemenyMinimum.kemeny {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (((AlbrightKemenyMinimum.normLap A).charpoly.roots.filter (· ≠ 0)).map (·⁻¹)).sum

/-- The first sentence of Conjecture 3.5, arXiv:2211.01495v2.
For each order with a nonedge joining the path endpoints, its derivative attains a lower bound. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n), ∃ dP : ℝ,
    HasDerivAt (fun t => AlbrightKemenyMinimum.kemeny
      (AlbrightKemenyMinimum.paramAdj (SimpleGraph.pathGraph n)
        ⟨0, by omega⟩ ⟨n - 1, by omega⟩ t)) dP 0 ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : Fin n) (dG : ℝ),
      G.Connected → a ≠ b →
      HasDerivAt (fun t => AlbrightKemenyMinimum.kemeny
        (AlbrightKemenyMinimum.paramAdj G a b t)) dG 0 →
      dP ≤ dG
