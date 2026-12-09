-- trureturing-ref: 150fa8326d7ceb83d193426db10090878718f520
import Target
import D5.S3.Combinatorics.SpectralGraph.AlbrightKemenyEdgeDerivativeRefutation

open D5.S3.Combinatorics.SpectralGraph.AlbrightKemenyEdgeDerivativeRefutation

private theorem connected_eq_pathGraph_two (G : SimpleGraph (Fin 2)) (hG : G.Connected) :
    G = SimpleGraph.pathGraph 2 := by
  have hadj : G.Adj (0 : Fin 2) 1 := by
    obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial (0 : Fin 2)
    fin_cases v
    · exact (G.irrefl hv).elim
    · exact hv
  ext x y
  fin_cases x <;> fin_cases y
  · simp
  · exact iff_of_true hadj (by decide)
  · exact iff_of_true hadj.symm (by decide)
  · simp

private theorem two_vertex_comparison (G : SimpleGraph (Fin 2)) [decG : DecidableRel G.Adj]
    (a b : Fin 2) (dG dP : ℝ) (hG : G.Connected) (hab : a ≠ b)
    (hD : HasDerivAt (fun t => kemeny (paramAdj G a b t)) dG 0)
    (hP : HasDerivAt (fun t => kemeny (paramAdj (SimpleGraph.pathGraph 2) 0 1 t)) dP 0) :
    dP ≤ dG := by
  let pathDec : DecidableRel (SimpleGraph.pathGraph 2).Adj := inferInstance
  have hEq := connected_eq_pathGraph_two G hG
  subst G
  have hDec : decG = pathDec := Subsingleton.elim _ _
  subst decG
  have hPair : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    fin_cases a <;> fin_cases b <;> simp_all
  rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hP.unique hD).le
  · have hSwap : (fun t => kemeny (paramAdj (SimpleGraph.pathGraph 2) 1 0 t)) =
          (fun t => kemeny (paramAdj (SimpleGraph.pathGraph 2) 0 1 t)) := by
      funext t
      simp only [paramAdj]
      rw [add_comm (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
    rw [hSwap] at hD
    exact (hP.unique hD).le

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro n hn G _ a b dG dP hG hab hD hP
  by_cases hn' : 3 ≤ n
  · obtain ⟨d, hd, hMin⟩ := h n hn'
    have heq : dP = d := hP.unique hd
    rw [heq]
    exact hMin G a b dG hG hab hD
  · have hTwo : n = 2 := by omega
    subst n
    exact two_vertex_comparison G a b dG dP hG hab hD hP
