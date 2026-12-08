-- trureturing-ref: 16ce4fe3b8422b0542e46736327f4bcae9168545
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24

open D5.S3.Combinatorics.EdgeLabeling

private theorem label_iff (D : Digraph (Fin 24)) (f : Fin 24 → ℤ) :
    DDMOGOrder24.IsDDMLabeling D f ↔ AceskaLortRippergerSparsest14.IsDDMLabeling D f := by
  constructor
  · rintro ⟨hb, hz⟩
    exact ⟨by simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling,
      Fintype.card_fin, Nat.cast_ofNat] using hb, 0, hz⟩
  · intro hf
    exact ⟨by simpa only [AceskaLortRippergerSparsest14.IsConsecutiveLabeling,
      Fintype.card_fin, Nat.cast_ofNat] using hf.1, DDMOGSparsest24.weight_eq_zero hf⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  have connected : IsLeast (DDMOGOrder24.arcCounts SimpleGraph.Connected) 36 := by
    simpa only [DDMOGOrder24.arcCounts, DDMOGOrder24.arcCount,
      AceskaLortRippergerSparsest14.edgeCount, label_iff] using
      DDMOGSparsest24.connectedArcCounts24_isLeast
  refine ⟨connected, ?_, ?_⟩
  · obtain ⟨D, f, ho, hc, hf, hm⟩ := connected.1
    exact ⟨D, f, ho, hc.preconnected.exists_adj_of_nontrivial, hf, hm⟩
  · rintro m ⟨D, f, ho, hn, hf, rfl⟩
    have hdegree (v : Fin 24) : 0 < D.toSimpleGraphInclusive.degree v :=
      (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hn v)
    have h := (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount D f ho
      ((label_iff D f).mp hf) hdegree).1
    simp only [Fintype.card_fin] at h
    change 36 ≤ AceskaLortRippergerSparsest14.edgeCount D
    omega
