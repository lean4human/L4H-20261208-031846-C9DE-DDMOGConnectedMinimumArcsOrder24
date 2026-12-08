import Mathlib

open scoped BigOperators

open Classical in
/-- The incoming label sum minus the outgoing label sum. -/
noncomputable def DDMOGOrder24.weight (D : Digraph (Fin 24)) (f : Fin 24 → ℤ)
    (v : Fin 24) : ℤ :=
  (∑ u, if u ∈ {u | D.Adj u v} then f u else 0) -
    (∑ u, if u ∈ {u | D.Adj v u} then f u else 0)

open Classical in
/-- Each ordered adjacent pair is counted once. -/
noncomputable def DDMOGOrder24.arcCount (D : Digraph (Fin 24)) : ℕ :=
  Fintype.card {e : Fin 24 × Fin 24 // D.Adj e.1 e.2}

/-- The consecutive labels are bijective and the common weight is zero. -/
def DDMOGOrder24.IsDDMLabeling (D : Digraph (Fin 24)) (f : Fin 24 → ℤ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 24) ∧ ∀ v, weight D f v = 0

/-- An admissible oriented graph is asymmetric and meets the specified underlying graph condition. -/
def DDMOGOrder24.arcCounts (condition : SimpleGraph (Fin 24) → Prop) : Set ℕ :=
  {m | ∃ (D : Digraph (Fin 24)) (f : Fin 24 → ℤ),
    Std.Asymm D.Adj ∧ condition D.toSimpleGraphInclusive ∧ IsDDMLabeling D f ∧ arcCount D = m}

/-- Question 1.15 at order 24, with the no-isolate comparison from Table 2. -/
def wishpool_target_prop : Prop :=
  IsLeast (DDMOGOrder24.arcCounts SimpleGraph.Connected) 36 ∧
    IsLeast (DDMOGOrder24.arcCounts (fun G => ∀ v, ∃ w, G.Adj v w)) 36
