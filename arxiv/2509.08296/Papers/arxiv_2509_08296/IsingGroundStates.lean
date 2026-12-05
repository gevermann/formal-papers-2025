module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08296.IsingHamiltonian

/-!
# Graph Ising Ground-State Theorems across All Parameter Regimes

Formalizes the exact ground-state classifications of Section 4.2 (line 918) of Kassahun Betre
and Nathan Lewis, *Dynamical Quantum Multigraphs* (`arXiv:2509.08296v1`), under standard Lean
axioms (see `Papers/arxiv-2509.08296/IsingSevenGroundStates.lean` for the `N = 7` Fig. 9
classification):

1. **Ferromagnetic regime (`E₀ < 0`)**: energy lower bound `J E₀ N C(N - 1, 2) ≤ E_Ising(G)`,
   unique ground state `K_N = ⊤` for `3 ≤ N` and `E₀ < E₁`, and mirror ground states `{⊤, ⊥}` at
   `E₀ = E₁ < 0`.
2. **Angle-free boundary regime (`E₀ = 0 < E₁`)**: `angleCount H = 0 ↔ ∀ v, H.degree v ≤ 1`,
   `E_Ising(G) = 0 ↔ ∀ v, d¹_v ≤ 1`, and exact unlabeled ground-state degeneracy `N / 2 + 1`.
3. **Antiferromagnetic regime (`0 < E₀, E₁`)**: Cauchy–Schwarz regular-graph lower bound,
   iff-characterization of equality via vertex regularity, convex-quadratic edge-balance
   minimization around `antiferroOptimalEdgeCount` showing `n₀* - n₁*` increases with `ΔE`, and
   balanced integer minimization `|2 n₀ - C(N, 2)| ≤ 1` when `0 < E₀ = E₁`.

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 4.2 (line 918).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

/-! ### 1. Ferromagnetic Ground-State Theorems (`E₀ < 0`) -/

/-- Ferromagnetic ground-state lower bound (`0 ≤ J`, `E₀ < 0`, `E₀ ≤ E₁`, line 918). -/
theorem isingGraphEnergy_ferro_le {N : ℕ} {J E₀ E₁ : ℝ} (hJ : 0 ≤ J) (hE₀ : E₀ < 0)
    (hE₀₁ : E₀ ≤ E₁) (G : SimpleGraph (Fin N)) :
    J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) ≤ isingGraphEnergy J E₀ E₁ G := by
  have hsum : (angleCount G : ℝ) + (angleCount Gᶜ : ℝ) ≤
      (N : ℝ) * ((N - 1).choose 2 : ℝ) := by exact_mod_cast angleCount_add_compl_le G
  have hb₁ : (0 : ℝ) ≤ (angleCount Gᶜ : ℝ) := Nat.cast_nonneg _
  have hdiff : isingGraphEnergy J E₀ E₁ G - J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) =
      J * ((-E₀) * ((N : ℝ) * ((N - 1).choose 2 : ℝ) -
        ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ))) + (E₁ - E₀) * (angleCount Gᶜ : ℝ)) := by
    rw [isingGraphEnergy_def]; ring
  have hnn : 0 ≤ isingGraphEnergy J E₀ E₁ G - J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    rw [hdiff]
    exact mul_nonneg hJ (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) hb₁))
  linarith

/-- Ferromagnetic unique ground-state theorem (`3 ≤ N`, `0 < J`, `E₀ < 0`, `E₀ < E₁`, line 918). -/
theorem isingGraphEnergy_ferro_eq_min_iff_eq_top {N : ℕ} (hN : 3 ≤ N) {J E₀ E₁ : ℝ}
    (hJ : 0 < J) (hE₀ : E₀ < 0) (hE₀₁ : E₀ < E₁) (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₁ G = J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) ↔ G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ isingGraphEnergy_top J E₀ E₁⟩
  have hsum : (angleCount G : ℝ) + (angleCount Gᶜ : ℝ) ≤
      (N : ℝ) * ((N - 1).choose 2 : ℝ) := by exact_mod_cast angleCount_add_compl_le G
  have hb₁ : (0 : ℝ) ≤ (angleCount Gᶜ : ℝ) := Nat.cast_nonneg _
  have hJ_mul : J * ((-E₀) * ((N : ℝ) * ((N - 1).choose 2 : ℝ) -
      ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ))) + (E₁ - E₀) * (angleCount Gᶜ : ℝ)) = 0 := by
    have : J * ((-E₀) * ((N : ℝ) * ((N - 1).choose 2 : ℝ) -
        ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ))) + (E₁ - E₀) * (angleCount Gᶜ : ℝ)) =
      isingGraphEnergy J E₀ E₁ G - J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
      rw [isingGraphEnergy_def]; ring
    linarith
  have hzero := (mul_eq_zero.mp hJ_mul).resolve_left (ne_of_gt hJ)
  have ht1 : 0 ≤ (-E₀) * ((N : ℝ) * ((N - 1).choose 2 : ℝ) -
      ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ))) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (E₁ - E₀) * (angleCount Gᶜ : ℝ) := mul_nonneg (by linarith) hb₁
  have hsum_eqR : (angleCount G : ℝ) + (angleCount Gᶜ : ℝ) =
      (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    have h := (mul_eq_zero.mp (by linarith : (-E₀) * ((N : ℝ) * ((N - 1).choose 2 : ℝ) -
      ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ))) = 0)).resolve_left (by linarith)
    linarith
  have hb₁_zeroR : (angleCount Gᶜ : ℝ) = 0 :=
    (mul_eq_zero.mp (by linarith : (E₁ - E₀) * (angleCount Gᶜ : ℝ) = 0)).resolve_left
      (by linarith)
  have hsum_eq : angleCount G + angleCount Gᶜ = N * (N - 1).choose 2 := by exact_mod_cast hsum_eqR
  have hb₁_zero : angleCount Gᶜ = 0 := by exact_mod_cast hb₁_zeroR
  rcases (angleCount_add_compl_eq_iff G).mp hsum_eq with rfl | rfl
  · rfl
  · rw [compl_bot, angleCount_top] at hb₁_zero
    have : 0 < N * (N - 1).choose 2 := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    omega

/-- Ferromagnetic mirror ground-state theorem at `E₀ = E₁ < 0` (`0 < J`, line 918). -/
theorem isingGraphEnergy_ferro_eq_min_iff_top_or_bot {N : ℕ} {J E₀ : ℝ}
    (hJ : 0 < J) (hE₀ : E₀ < 0) (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J E₀ E₀ G = J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) ↔
      G = ⊤ ∨ G = ⊥ := by
  rw [← angleCount_add_compl_eq_iff G]
  have hcast : angleCount G + angleCount Gᶜ = N * (N - 1).choose 2 ↔
      ((angleCount G : ℝ) + (angleCount Gᶜ : ℝ)) = (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
    norm_cast
  rw [hcast]
  refine ⟨fun heq ↦ ?_, fun hsum ↦ by rw [isingGraphEnergy_def]; linear_combination J * E₀ * hsum⟩
  have hfac : J * E₀ * (((angleCount G : ℝ) + (angleCount Gᶜ : ℝ)) -
      (N : ℝ) * ((N - 1).choose 2 : ℝ)) = 0 := by
    have : J * E₀ * (((angleCount G : ℝ) + (angleCount Gᶜ : ℝ)) -
        (N : ℝ) * ((N - 1).choose 2 : ℝ)) =
      isingGraphEnergy J E₀ E₀ G - J * E₀ * (N : ℝ) * ((N - 1).choose 2 : ℝ) := by
      rw [isingGraphEnergy_def]; ring
    linarith
  have := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (ne_of_gt hJ) (ne_of_lt hE₀))
  linarith

/-! ### 2. Angle-Free Ground-State Degeneracy (`E₀ = 0 < E₁`) -/

/-- A graph `H` is angle-free (`angleCount H = 0`) iff every vertex has degree at most `1`. -/
theorem angleCount_eq_zero_iff {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (H.neighborSet v)] :
    angleCount H = 0 ↔ ∀ v : Fin N, H.degree v ≤ 1 := by
  rw [angleCount_eq_sum_degree H, Finset.sum_eq_zero_iff]; refine forall_congr' fun v ↦ ?_
  simp only [Finset.mem_univ, forall_true_left]; refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt; have := Nat.choose_pos (n := H.degree v) (k := 2) (by omega); omega
  · rcases eq_or_lt_of_le hle with h1 | h0
    · rw [h1]; decide
    · rw [show H.degree v = 0 by omega]; decide

/-- Nonnegativity of `isingGraphEnergy J 0 E₁ G` for `E₀ = 0`, `0 ≤ E₁`, `0 ≤ J`. -/
theorem isingGraphEnergy_zero_nonneg {N : ℕ} {J E₁ : ℝ} (hJ : 0 ≤ J) (hE₁ : 0 ≤ E₁)
    (G : SimpleGraph (Fin N)) : 0 ≤ isingGraphEnergy J 0 E₁ G := by
  rw [isingGraphEnergy_def, zero_mul, zero_add]; positivity

/-- Boundary ground-state characterization `isingGraphEnergy J 0 E₁ G = 0 ↔ angleCount Gᶜ = 0`. -/
theorem isingGraphEnergy_zero_eq_zero_iff_angleCount {N : ℕ} {J E₁ : ℝ}
    (hJ : 0 < J) (hE₁ : 0 < E₁) (G : SimpleGraph (Fin N)) :
    isingGraphEnergy J 0 E₁ G = 0 ↔ angleCount Gᶜ = 0 := by
  rw [isingGraphEnergy_def, zero_mul, zero_add, mul_eq_zero, mul_eq_zero]
  simp [ne_of_gt hJ, ne_of_gt hE₁]

/-- Boundary ground-state degree characterization `isingGraphEnergy J 0 E₁ G = 0 ↔ ∀ v, d¹_v ≤ 1`.
-/
theorem isingGraphEnergy_zero_eq_zero_iff_degree_le_one {N : ℕ} {J E₁ : ℝ}
    (hJ : 0 < J) (hE₁ : 0 < E₁) (G : SimpleGraph (Fin N))
    [∀ v, Fintype (Gᶜ.neighborSet v)] :
    isingGraphEnergy J 0 E₁ G = 0 ↔ ∀ v : Fin N, Gᶜ.degree v ≤ 1 := by
  rw [isingGraphEnergy_zero_eq_zero_iff_angleCount hJ hE₁, angleCount_eq_zero_iff Gᶜ]

private def standardMatching (N m : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1 ∧ i.1 < 2 * m ∧ j.1 < 2 * m
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h2.symm, h4, h3⟩⟩
  loopless := ⟨fun _ ⟨_, hne, _⟩ ↦ hne rfl⟩

private theorem degree_standardMatching {N m : ℕ} (hm : 2 * m ≤ N) (v : Fin N)
    [Fintype ((standardMatching N m).neighborSet v)] :
    (standardMatching N m).degree v = if v.1 < 2 * m then 1 else 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; split_ifs with hv
  · by_cases hmod : v.1 % 2 = 0
    · let w₀ : Fin N := ⟨v.1 + 1, by omega⟩
      have hnb : (standardMatching N m).neighborFinset v = {w₀} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]
        simp only [standardMatching, Finset.mem_singleton, Fin.ext_iff, w₀]; omega
      rw [hnb, Finset.card_singleton]
    · let w₀ : Fin N := ⟨v.1 - 1, by omega⟩
      have hnb : (standardMatching N m).neighborFinset v = {w₀} := by
        ext w; rw [SimpleGraph.mem_neighborFinset]
        simp only [standardMatching, Finset.mem_singleton, Fin.ext_iff, w₀]; omega
      rw [hnb, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w; rw [SimpleGraph.mem_neighborFinset]; simp only [standardMatching]; omega

private theorem natCard_edgeSet_standardMatching {N m : ℕ} (hm : 2 * m ≤ N) :
    Nat.card (standardMatching N m).edgeSet = m := by
  classical
  have hdeg := sum_degrees_eq_two_mul_natCard_edgeSet (standardMatching N m)
  simp_rw [degree_standardMatching hm] at hdeg
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    at hdeg
  have hcard : (Finset.univ.filter (fun v : Fin N ↦ v.1 < 2 * m)).card = 2 * m := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
    have hmap : (Finset.univ.filter (fun v : Fin N ↦ v.1 < 2 * m)).map
        ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * m) := by
      ext k; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨v, hk⟩ ↦ hk.2 ▸ hk.1, fun hk ↦ ⟨⟨k, by omega⟩, hk, rfl⟩⟩
    rw [hmap, Finset.card_range]
  omega

private theorem natCard_edgeSet_permSimpleGraph_aux {N : ℕ} (π : Equiv.Perm (Fin N))
    (H : SimpleGraph (Fin N)) : Nat.card (permSimpleGraph π H).edgeSet = Nat.card H.edgeSet := by
  classical
  have h1 := sum_degrees_eq_two_mul_natCard_edgeSet (permSimpleGraph π H)
  have h2 := sum_degrees_eq_two_mul_natCard_edgeSet H
  simp_rw [degree_permSimpleGraph] at h1; rw [Equiv.sum_comp π⁻¹ (fun v ↦ H.degree v)] at h1
  omega

private theorem degree_le_one_iff_adj_unique {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (H.neighborSet v)] :
    (∀ v : Fin N, H.degree v ≤ 1) ↔ ∀ x y z : Fin N, H.Adj x y → H.Adj x z → y = z := by
  classical
  refine ⟨fun hdeg x y z hxy hxz ↦ ?_, fun huniq v ↦ ?_⟩
  · by_contra hyz
    have hsub : ({y, z} : Finset (Fin N)) ⊆ H.neighborFinset x := fun t ht ↦ by
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ hxy)
        (fun h ↦ Finset.mem_singleton.mp h ▸ hxz)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hyz, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hdeg x; omega
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro y hy z hz; rw [SimpleGraph.mem_neighborFinset] at hy hz; exact huniq v y z hy hz

private theorem perm_apply_inv {N : ℕ} (σ : Equiv.Perm (Fin N)) (z : Fin N) : σ (σ⁻¹ z) = z := by
  change (σ * σ⁻¹) z = z; rw [mul_inv_cancel]; rfl

private theorem exists_perm_standardMatching {N : ℕ} (m : ℕ) :
    ∀ H : SimpleGraph (Fin N),
      (∀ x y z : Fin N, H.Adj x y → H.Adj x z → y = z) → Nat.card H.edgeSet = m →
        ∃ π : Equiv.Perm (Fin N), permSimpleGraph π (standardMatching N m) = H := by
  classical
  induction m with
  | zero =>
    intro H _ hm0; refine ⟨1, ?_⟩; rw [permSimpleGraph_one]
    have hsum := sum_degrees_eq_two_mul_natCard_edgeSet H
    rw [hm0, mul_zero, Finset.sum_eq_zero_iff] at hsum
    ext i j; simp only [standardMatching, Nat.mul_zero, Nat.not_lt_zero, and_false, false_iff]
    intro hadj; have hmem : j ∈ H.neighborFinset i := (H.mem_neighborFinset i j).mpr hadj
    have h0 : (H.neighborFinset i).card = 0 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hsum i (Finset.mem_univ i)
    rw [Finset.card_eq_zero.mp h0] at hmem; exact Finset.notMem_empty j hmem
  | succ m ih =>
    intro H huniq hm
    have hdeg := (degree_le_one_iff_adj_unique H).mpr huniq
    have hsum_H := sum_degrees_eq_two_mul_natCard_edgeSet H; rw [hm] at hsum_H
    have h2m_le : 2 * (m + 1) ≤ N := by
      have hle : ∑ v : Fin N, H.degree v ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum fun v _ ↦ hdeg v
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
      omega
    obtain ⟨u, hu_pos⟩ : ∃ u : Fin N, 0 < H.degree u := by
      by_contra hall; push Not at hall
      have hz := Finset.sum_eq_zero (s := Finset.univ) fun v _ ↦ Nat.le_zero.mp (hall v); omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hu_pos
    rcases hu_pos with ⟨w, hw_mem⟩
    have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw_mem
    have huw_ne : u ≠ w := H.ne_of_adj huw
    let H' : SimpleGraph (Fin N) :=
      { Adj := fun x y ↦ H.Adj x y ∧ s(x, y) ≠ s(u, w)
        symm := ⟨fun x y ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ ↦ H.ne_of_adj h1 rfl⟩ }
    have hm_H' : Nat.card H'.edgeSet = m := by
      have hfin : H'.edgeFinset = H.edgeFinset.erase s(u, w) := by
        ext e; induction e using Sym2.ind with
        | _ x y => simp [H', SimpleGraph.mem_edgeFinset, and_comm]
      have hc1 : Nat.card H'.edgeSet = H'.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
      have hc2 : Nat.card H.edgeSet = H.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
      rw [hc1, hfin, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huw), ← hc2, hm]
      omega
    obtain ⟨π', hπ'⟩ := ih H' (fun x y z h1 h2 ↦ huniq x y z h1.1 h2.1) hm_H'
    let a : Fin N := π'⁻¹ u; let b : Fin N := π'⁻¹ w
    have hab : a ≠ b := π'.symm.injective.ne huw_ne
    have hiso_u : ∀ z : Fin N, ¬ H'.Adj u z := fun z ⟨huz, hne⟩ ↦
      hne (by rw [huniq u z w huz huw])
    have hiso_w : ∀ z : Fin N, ¬ H'.Adj w z := fun z ⟨hwz, hne⟩ ↦
      hne (by rw [huniq w z u hwz huw.symm, Sym2.eq_swap])
    have ha_ge : 2 * m ≤ a.1 := by
      by_contra hlt; have hdeg1 := degree_standardMatching (N := N) (m := m) (by omega) a
      simp only [show a.1 < 2 * m by omega, ↓reduceIte,
        ← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
      rcases Finset.card_pos.mp (by omega : 0 < ((standardMatching N m).neighborFinset a).card)
        with ⟨z, hz⟩
      have hadj : (permSimpleGraph π' (standardMatching N m)).Adj u (π' z) := by
        rw [permSimpleGraph_adj]
        simpa [a] using ((standardMatching N m).mem_neighborFinset a z).mp hz
      rw [hπ'] at hadj; exact hiso_u (π' z) hadj
    have hb_ge : 2 * m ≤ b.1 := by
      by_contra hlt; have hdeg1 := degree_standardMatching (N := N) (m := m) (by omega) b
      simp only [show b.1 < 2 * m by omega, ↓reduceIte,
        ← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
      rcases Finset.card_pos.mp (by omega : 0 < ((standardMatching N m).neighborFinset b).card)
        with ⟨z, hz⟩
      have hadj : (permSimpleGraph π' (standardMatching N m)).Adj w (π' z) := by
        rw [permSimpleGraph_adj]
        simpa [b] using ((standardMatching N m).mem_neighborFinset b z).mp hz
      rw [hπ'] at hadj; exact hiso_w (π' z) hadj
    let p₀ : Fin N := ⟨2 * m, by omega⟩; let p₁ : Fin N := ⟨2 * m + 1, by omega⟩
    have hp₀₁ : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
    have hsm_succ : ∀ i j : Fin N, (standardMatching N (m + 1)).Adj i j ↔
        (standardMatching N m).Adj i j ∨ (i = p₀ ∧ j = p₁) ∨ (i = p₁ ∧ j = p₀) := fun i j ↦ by
      simp only [standardMatching, Fin.ext_iff, p₀, p₁]; omega
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap p₀ a; let b' : Fin N := σ₁ b
    have hb'_ge : 2 * m ≤ b'.1 := by
      change 2 * m ≤ (Equiv.swap p₀ a b).1
      rw [Equiv.swap_apply_def]; split_ifs <;> simp [p₀, ha_ge, hb_ge]
    have hb'_ne_p₀ : b' ≠ p₀ := fun h ↦
      hab (by have := congrArg σ₁ h; simpa [b', σ₁] using this.symm)
    let σ : Equiv.Perm (Fin N) := σ₁ * Equiv.swap p₁ b'
    have hσ_p₀ : σ p₀ = a := by simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hp₀₁ hb'_ne_p₀.symm]
    have hσ_p₁ : σ p₁ = b := by simp [σ, σ₁, b']
    have hσ_lt : ∀ z : Fin N, z.1 < 2 * m → σ z = z := fun z hz ↦ by
      simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne (show z ≠ p₁ by simp [p₁, Fin.ext_iff]; omega)
          (show z ≠ b' by simp [Fin.ext_iff]; omega),
        Equiv.swap_apply_of_ne_of_ne (show z ≠ p₀ by simp [p₀, Fin.ext_iff]; omega)
          (show z ≠ a by simp [Fin.ext_iff]; omega)]
    have hσ_inv_lt : ∀ z : Fin N, z.1 < 2 * m → σ⁻¹ z = z := fun z hz ↦
      σ.injective (by rw [perm_apply_inv, hσ_lt z hz])
    have hσ_adj_m : ∀ i j : Fin N,
        (standardMatching N m).Adj (σ⁻¹ i) (σ⁻¹ j) ↔ (standardMatching N m).Adj i j := fun i j ↦
      ⟨fun h ↦ by
        have hi : i = σ (σ⁻¹ i) := (perm_apply_inv σ i).symm
        have hj : j = σ (σ⁻¹ j) := (perm_apply_inv σ j).symm
        rw [hσ_lt _ h.2.2.1] at hi; rw [hσ_lt _ h.2.2.2] at hj; rwa [hi, hj],
       fun h ↦ by rwa [hσ_inv_lt _ h.2.2.1, hσ_inv_lt _ h.2.2.2]⟩
    have hσ_eq_p₀ : ∀ i : Fin N, σ⁻¹ i = p₀ ↔ i = a := fun i ↦
      ⟨fun h ↦ by rw [← hσ_p₀, ← h, perm_apply_inv],
       fun h ↦ σ.injective (by rw [perm_apply_inv, hσ_p₀, h])⟩
    have hσ_eq_p₁ : ∀ i : Fin N, σ⁻¹ i = p₁ ↔ i = b := fun i ↦
      ⟨fun h ↦ by rw [← hσ_p₁, ← h, perm_apply_inv],
       fun h ↦ σ.injective (by rw [perm_apply_inv, hσ_p₁, h])⟩
    refine ⟨π' * σ, ?_⟩; rw [permSimpleGraph_mul]; ext x y
    rw [permSimpleGraph_adj, permSimpleGraph_adj, hsm_succ, hσ_adj_m, hσ_eq_p₀, hσ_eq_p₀,
      hσ_eq_p₁, hσ_eq_p₁, ← permSimpleGraph_adj, hπ']
    have hxa : π'⁻¹ x = a ↔ x = u := π'.symm.injective.eq_iff
    have hxb : π'⁻¹ x = b ↔ x = w := π'.symm.injective.eq_iff
    have hya : π'⁻¹ y = a ↔ y = u := π'.symm.injective.eq_iff
    have hyb : π'⁻¹ y = b ↔ y = w := π'.symm.injective.eq_iff
    rw [hxa, hxb, hya, hyb]; dsimp only [H']; rw [ne_eq, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim And.left fun h' ↦ h'.elim (fun ⟨rfl, rfl⟩ ↦ huw)
      (fun ⟨rfl, rfl⟩ ↦ huw.symm), fun h ↦ by tauto⟩

/-- Exact unlabeled ground-state degeneracy `N / 2 + 1` at `E₀ = 0`, `0 < E₁`, `0 < J`
(Section 4.2, line 918 & Fig. 9). -/
theorem card_unlabeled_groundStates_zero_regime {N : ℕ} {J E₁ : ℝ}
    (hJ : 0 < J) (hE₁ : 0 < E₁) :
    (Finset.univ.filter (fun G_u : UnlabeledSimpleGraph N ↦
      isingGraphEnergy J 0 E₁ G_u.out = 0)).card = N / 2 + 1 := by
  classical
  let complUnlabeled : UnlabeledSimpleGraph N → UnlabeledSimpleGraph N :=
    fun G_u ↦ toUnlabeledSimpleGraph (G_u.out)ᶜ
  have hbij_compl : (Finset.univ.filter (fun G_u : UnlabeledSimpleGraph N ↦
        isingGraphEnergy J 0 E₁ G_u.out = 0)).card =
      (Finset.univ.filter (fun H_u : UnlabeledSimpleGraph N ↦
        angleCount H_u.out = 0)).card := by
    refine Finset.card_bij (fun G_u _ ↦ complUnlabeled G_u) ?_ ?_ ?_
    · intro G_u hG_u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        isingGraphEnergy_zero_eq_zero_iff_angleCount hJ hE₁] at hG_u ⊢
      rcases toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out (complUnlabeled G_u))
        with ⟨π, hπ⟩
      rwa [← hπ, angleCount_permSimpleGraph]
    · intro G₁ _ G₂ _ heq
      rcases toUnlabeledSimpleGraph_eq_iff.mp heq with ⟨π, hπ⟩; rw [permSimpleGraph_compl] at hπ
      calc G₁ = toUnlabeledSimpleGraph G₁.out := (toUnlabeledSimpleGraph_out G₁).symm
        _ = toUnlabeledSimpleGraph G₂.out :=
          toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, by simpa using congrArg compl hπ⟩
        _ = G₂ := toUnlabeledSimpleGraph_out G₂
    · intro H_u hH_u; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH_u
      let G_u := toUnlabeledSimpleGraph (H_u.out)ᶜ
      rcases toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out G_u) with ⟨π, hπ⟩
      have hcompl_G : (G_u.out)ᶜ = permSimpleGraph π H_u.out := by
        rw [← hπ, permSimpleGraph_compl, compl_compl]
      refine ⟨G_u, by simp [isingGraphEnergy_zero_eq_zero_iff_angleCount hJ hE₁, hcompl_G,
        angleCount_permSimpleGraph, hH_u], ?_⟩
      dsimp [complUnlabeled]
      rw [hcompl_G, toUnlabeledSimpleGraph_permSimpleGraph, toUnlabeledSimpleGraph_out]
  rw [hbij_compl, ← Finset.card_range (N / 2 + 1)]
  refine Finset.card_bij (fun H_u _ ↦ Nat.card H_u.out.edgeSet) ?_ ?_ ?_
  · intro H_u hH_u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, angleCount_eq_zero_iff] at hH_u
    have hsum := sum_degrees_eq_two_mul_natCard_edgeSet H_u.out
    have hle : ∑ v : Fin N, H_u.out.degree v ≤ ∑ _v : Fin N, 1 := Finset.sum_le_sum fun v _ ↦ hH_u v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    exact Finset.mem_range.mpr (by omega)
  · intro H₁ hH₁ H₂ hH₂ hm_eq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, angleCount_eq_zero_iff,
      degree_le_one_iff_adj_unique] at hH₁ hH₂
    set m₀ := Nat.card H₁.out.edgeSet
    obtain ⟨π₁, hπ₁⟩ := exists_perm_standardMatching m₀ H₁.out hH₁ rfl
    obtain ⟨π₂, hπ₂⟩ := exists_perm_standardMatching m₀ H₂.out hH₂ hm_eq.symm
    calc H₁ = toUnlabeledSimpleGraph H₁.out := (toUnlabeledSimpleGraph_out H₁).symm
      _ = toUnlabeledSimpleGraph (standardMatching N m₀) := by
        rw [← hπ₁, toUnlabeledSimpleGraph_permSimpleGraph]
      _ = toUnlabeledSimpleGraph H₂.out := by rw [← hπ₂, toUnlabeledSimpleGraph_permSimpleGraph]
      _ = H₂ := toUnlabeledSimpleGraph_out H₂
  · intro m hm
    have h2m : 2 * m ≤ N := by have := Finset.mem_range.mp hm; omega
    let H_u := toUnlabeledSimpleGraph (standardMatching N m)
    rcases toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out H_u) with ⟨π, hπ⟩
    refine ⟨H_u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hπ, angleCount_permSimpleGraph, angleCount_eq_zero_iff]
      intro v; rw [degree_standardMatching h2m]; split_ifs <;> omega
    · rw [← hπ, natCard_edgeSet_permSimpleGraph_aux, natCard_edgeSet_standardMatching h2m]

/-! ### 3. Antiferromagnetic Cauchy–Schwarz Regular-Graph Theorems (`0 < E₀, E₁`) -/

private theorem card_mul_sum_sq_sub_sq_sum {N : ℕ} (f : Fin N → ℝ) :
    (N : ℝ) * (∑ i : Fin N, f i ^ 2) - (∑ i : Fin N, f i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (f i - f j) ^ 2 := by
  have hexp : ∀ i j : Fin N, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 :=
    fun _ _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprod : ∑ i : Fin N, f i * (∑ j : Fin N, f j) = (∑ i : Fin N, f i) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  simp_rw [← Finset.mul_sum]; rw [hprod]; ring

private theorem isingGraphEnergy_regular_gap {N : ℕ} (hN : 1 ≤ N) (J E₀ E₁ : ℝ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {n₀ : ℕ} (hn₀ : Nat.card G.edgeSet = n₀) :
    isingGraphEnergy J E₀ E₁ G -
      (J * (2 * E₀ * (n₀ : ℝ) ^ 2 / (N : ℝ) +
          2 * E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ) ^ 2 / (N : ℝ)) -
        J * (E₀ * (n₀ : ℝ) + E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ))) =
      (J * (E₀ + E₁) / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, ((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₁ : Nat.card Gᶜ.edgeSet = N.choose 2 - n₀ := by have := natCard_edgeSet_add_compl G; omega
  have hsum_d0 : (∑ i : Fin N, (G.degree i : ℝ)) = 2 * (n₀ : ℝ) := by
    have h := sum_degrees_eq_two_mul_natCard_edgeSet G; rw [hn₀] at h; exact_mod_cast h
  have hsum_d1 : (∑ i : Fin N, (Gᶜ.degree i : ℝ)) = 2 * ((N.choose 2 - n₀ : ℕ) : ℝ) := by
    have h := sum_degrees_eq_two_mul_natCard_edgeSet Gᶜ; rw [hn₁] at h; exact_mod_cast h
  have hd_compl_diff : ∀ i j : Fin N, ((Gᶜ.degree i : ℝ) - (Gᶜ.degree j : ℝ)) ^ 2 =
      ((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 := fun i j ↦ by
    have hdi : G.degree i ≤ N - 1 := by
      have hlt := G.degree_lt_card_verts i; rw [Fintype.card_fin] at hlt; omega
    have hdj : G.degree j ≤ N - 1 := by
      have hlt := G.degree_lt_card_verts j; rw [Fintype.card_fin] at hlt; omega
    have hci : (Gᶜ.degree i : ℝ) = (N : ℝ) - 1 - (G.degree i : ℝ) := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdi, Nat.cast_sub hN]
      push_cast; ring
    have hcj : (Gᶜ.degree j : ℝ) = (N : ℝ) - 1 - (G.degree j : ℝ) := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdj, Nat.cast_sub hN]
      push_cast; ring
    rw [hci, hcj]; ring
  set D := ∑ i : Fin N, ∑ j : Fin N, ((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2
  have hlag0 := card_mul_sum_sq_sub_sq_sum (fun i : Fin N ↦ (G.degree i : ℝ))
  have hlag1 := card_mul_sum_sq_sub_sq_sum (fun i : Fin N ↦ (Gᶜ.degree i : ℝ))
  simp_rw [hd_compl_diff] at hlag1; rw [hsum_d0] at hlag0; rw [hsum_d1] at hlag1
  have hsq0 : ∑ i : Fin N, (G.degree i : ℝ) ^ 2 =
      (4 * (n₀ : ℝ) ^ 2 + (1 / 2 : ℝ) * D) / (N : ℝ) := by rw [eq_div_iff hN_ne]; linarith
  have hsq1 : ∑ i : Fin N, (Gᶜ.degree i : ℝ) ^ 2 =
      (4 * ((N.choose 2 - n₀ : ℕ) : ℝ) ^ 2 + (1 / 2 : ℝ) * D) / (N : ℝ) := by
    rw [eq_div_iff hN_ne]; linarith
  rw [isingGraphEnergy_recast_second, hn₀, hn₁, hsq0, hsq1]; field_simp [hN_ne]; ring

/-- Antiferromagnetic Cauchy–Schwarz regular-graph lower bound (`1 ≤ N`, `0 < J, E₀, E₁`). -/
theorem isingGraphEnergy_antiferro_ge_regular_bound {N : ℕ} (hN : 1 ≤ N) {J E₀ E₁ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (hE₁ : 0 < E₁) (G : SimpleGraph (Fin N)) {n₀ : ℕ}
    (hn₀ : Nat.card G.edgeSet = n₀) :
    J * (2 * E₀ * (n₀ : ℝ) ^ 2 / (N : ℝ) +
        2 * E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ) ^ 2 / (N : ℝ)) -
      J * (E₀ * (n₀ : ℝ) + E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ)) ≤
      isingGraphEnergy J E₀ E₁ G := by
  classical
  have hgap := isingGraphEnergy_regular_gap hN J E₀ E₁ G hn₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoef_nn : 0 ≤ J * (E₀ + E₁) / (4 * (N : ℝ)) :=
    div_nonneg (mul_nonneg (le_of_lt hJ) (le_of_lt (add_pos hE₀ hE₁))) (by positivity)
  have hrhs_nn : 0 ≤ (J * (E₀ + E₁) / (4 * (N : ℝ))) *
      ∑ i : Fin N, ∑ j : Fin N, ((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 :=
    mul_nonneg hcoef_nn (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Equality case of the antiferromagnetic Cauchy–Schwarz bound: attained iff `G` is regular. -/
theorem isingGraphEnergy_antiferro_eq_regular_bound_iff {N : ℕ} (hN : 1 ≤ N) {J E₀ E₁ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (hE₁ : 0 < E₁) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {n₀ : ℕ} (hn₀ : Nat.card G.edgeSet = n₀) :
    isingGraphEnergy J E₀ E₁ G =
      J * (2 * E₀ * (n₀ : ℝ) ^ 2 / (N : ℝ) +
          2 * E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ) ^ 2 / (N : ℝ)) -
        J * (E₀ * (n₀ : ℝ) + E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ)) ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  have hgap := isingGraphEnergy_regular_gap hN J E₀ E₁ G hn₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoef_pos : 0 < J * (E₀ + E₁) / (4 * (N : ℝ)) :=
    div_pos (mul_pos hJ (add_pos hE₀ hE₁)) (by positivity)
  refine ⟨fun heq ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · have hprod_zero : (J * (E₀ + E₁) / (4 * (N : ℝ))) *
        ∑ i : Fin N, ∑ j : Fin N, ((G.degree i : ℝ) - (G.degree j : ℝ)) ^ 2 = 0 := by linarith
    have hsum_zero := (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hcoef_pos)
    have hall : ∀ i j : Fin N, G.degree i = G.degree j := fun i j ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
      exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
    exact ⟨G.degree ⟨0, hN⟩, fun v ↦ hall v ⟨0, hN⟩⟩
  · have hall : ∀ i : Fin N, G.degree i = d := hd
    simp_rw [hall, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at hgap
    linarith

/-- Regular-graph energy lower bound viewed as a function of real edge count `x = n₀`
(Section 4.2, line 918). -/
noncomputable def antiferroRegularBound (N : ℕ) (J E₀ E₁ x : ℝ) : ℝ :=
  J * (2 * E₀ * x ^ 2 / (N : ℝ) + 2 * E₁ * ((N.choose 2 : ℝ) - x) ^ 2 / (N : ℝ)) -
    J * (E₀ * x + E₁ * ((N.choose 2 : ℝ) - x))

/-- Optimal real edge count `n₀* = C(N, 2) / 2 + N(N - 2)/4 · (E₁ - E₀)/(E₀ + E₁)` minimizing
`antiferroRegularBound N J E₀ E₁`. -/
noncomputable def antiferroOptimalEdgeCount (N : ℕ) (E₀ E₁ : ℝ) : ℝ :=
  (N.choose 2 : ℝ) / 2 + (N : ℝ) * ((N : ℝ) - 2) / 4 * ((E₁ - E₀) / (E₀ + E₁))

private theorem antiferroRegularBound_nat {N : ℕ} (J E₀ E₁ : ℝ) {n₀ : ℕ} (hn₀ : n₀ ≤ N.choose 2) :
    antiferroRegularBound N J E₀ E₁ (n₀ : ℝ) =
      J * (2 * E₀ * (n₀ : ℝ) ^ 2 / (N : ℝ) +
          2 * E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ) ^ 2 / (N : ℝ)) -
        J * (E₀ * (n₀ : ℝ) + E₁ * ((N.choose 2 - n₀ : ℕ) : ℝ)) := by
  simp only [antiferroRegularBound, Nat.cast_sub hn₀]

/-- Completed-square decomposition of `antiferroRegularBound` around `antiferroOptimalEdgeCount`
for `1 ≤ N` and `E₀ + E₁ ≠ 0`. -/
theorem antiferroRegularBound_eq_completed_square {N : ℕ} (hN : 1 ≤ N) (J E₀ E₁ x : ℝ)
    (hsum : E₀ + E₁ ≠ 0) :
    antiferroRegularBound N J E₀ E₁ x =
      antiferroRegularBound N J E₀ E₁ (antiferroOptimalEdgeCount N E₀ E₁) +
        (2 * J * (E₀ + E₁) / (N : ℝ)) * (x - antiferroOptimalEdgeCount N E₀ E₁) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [antiferroRegularBound, antiferroOptimalEdgeCount]
  rw [nat_choose_two_cast N]
  field_simp [hN_ne, hsum]
  ring

/-- Global minimum of `antiferroRegularBound N J E₀ E₁` is attained at `antiferroOptimalEdgeCount`
(`1 ≤ N`, `0 ≤ J`, `0 < E₀, E₁`). -/
theorem antiferroRegularBound_optimal_le {N : ℕ} (hN : 1 ≤ N) {J E₀ E₁ : ℝ} (hJ : 0 ≤ J)
    (hE₀ : 0 < E₀) (hE₁ : 0 < E₁) (x : ℝ) :
    antiferroRegularBound N J E₀ E₁ (antiferroOptimalEdgeCount N E₀ E₁) ≤
      antiferroRegularBound N J E₀ E₁ x := by
  have hsum : E₀ + E₁ ≠ 0 := ne_of_gt (add_pos hE₀ hE₁)
  rw [antiferroRegularBound_eq_completed_square hN J E₀ E₁ x hsum]
  have hnn : 0 ≤ (2 * J * (E₀ + E₁) / (N : ℝ)) * (x - antiferroOptimalEdgeCount N E₀ E₁) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hJ) (le_of_lt (add_pos hE₀ hE₁)))
      (Nat.cast_nonneg N)) (sq_nonneg _)
  linarith

/-- Global energy lower bound in terms of `antiferroOptimalEdgeCount` (`1 ≤ N`, `0 < J, E₀, E₁`). -/
theorem isingGraphEnergy_antiferro_ge_optimal_bound {N : ℕ} (hN : 1 ≤ N) {J E₀ E₁ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (hE₁ : 0 < E₁) (G : SimpleGraph (Fin N)) :
    antiferroRegularBound N J E₀ E₁ (antiferroOptimalEdgeCount N E₀ E₁) ≤
      isingGraphEnergy J E₀ E₁ G := by
  have hle_n : Nat.card G.edgeSet ≤ N.choose 2 := by
    have h := natCard_edgeSet_add_compl G; omega
  have h1 := antiferroRegularBound_optimal_le hN (le_of_lt hJ) hE₀ hE₁ (Nat.card G.edgeSet : ℝ)
  have h2 := isingGraphEnergy_antiferro_ge_regular_bound hN hJ hE₀ hE₁ G rfl
  rw [antiferroRegularBound_nat J E₀ E₁ hle_n] at h1
  linarith

/-- Exact optimal edge-imbalance formula `n₀* - n₁* = (N(N - 2) / 2) · (E₁ - E₀) / (E₀ + E₁)`.
-/
theorem antiferroOptimalEdgeImbalance_eq (N : ℕ) (E₀ E₁ : ℝ) :
    2 * antiferroOptimalEdgeCount N E₀ E₁ - (N.choose 2 : ℝ) =
      (N : ℝ) * ((N : ℝ) - 2) / 2 * ((E₁ - E₀) / (E₀ + E₁)) := by
  dsimp only [antiferroOptimalEdgeCount]; ring

/-- For `3 ≤ N` and `0 < E₀ < E₁`, the optimal graph has strictly more `|0⟩`-edges than
`|1⟩`-edges (`0 < n₀* - n₁*`, line 918). -/
theorem antiferroOptimalEdgeImbalance_pos {N : ℕ} (hN : 3 ≤ N) {E₀ E₁ : ℝ}
    (hE₀ : 0 < E₀) (hE₀₁ : E₀ < E₁) :
    0 < 2 * antiferroOptimalEdgeCount N E₀ E₁ - (N.choose 2 : ℝ) := by
  rw [antiferroOptimalEdgeImbalance_eq]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))
    (div_pos (sub_pos.mpr hE₀₁) (add_pos hE₀ (lt_trans hE₀ hE₀₁)))

/-- For `3 ≤ N`, the optimal edge imbalance `n₀* - n₁*` strictly increases with the normalized gap
`(E₁ - E₀) / (E₀ + E₁)` (line 918). -/
theorem antiferroOptimalEdgeImbalance_strictMono {N : ℕ} (hN : 3 ≤ N) {E₀ E₁ E₀' E₁' : ℝ}
    (hgap : (E₁ - E₀) / (E₀ + E₁) < (E₁' - E₀') / (E₀' + E₁')) :
    2 * antiferroOptimalEdgeCount N E₀ E₁ - (N.choose 2 : ℝ) <
      2 * antiferroOptimalEdgeCount N E₀' E₁' - (N.choose 2 : ℝ) := by
  rw [antiferroOptimalEdgeImbalance_eq, antiferroOptimalEdgeImbalance_eq]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_lt_mul_of_pos_left hgap (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))

/-- With fixed total `E₀ + E₁ > 0`, increasing `ΔE = E₁ - E₀` strictly increases `n₀* - n₁*`. -/
theorem antiferroOptimalEdgeImbalance_strictMono_fixed_sum {N : ℕ} (hN : 3 ≤ N) {E₀ E₁ E₀' E₁' : ℝ}
    (hsum_pos : 0 < E₀ + E₁) (hsum_eq : E₀ + E₁ = E₀' + E₁') (hΔ : E₁ - E₀ < E₁' - E₀') :
    2 * antiferroOptimalEdgeCount N E₀ E₁ - (N.choose 2 : ℝ) <
      2 * antiferroOptimalEdgeCount N E₀' E₁' - (N.choose 2 : ℝ) := by
  refine antiferroOptimalEdgeImbalance_strictMono hN ?_
  rw [← hsum_eq]
  exact div_lt_div_of_pos_right hΔ hsum_pos

/-- With fixed positive `E₁`, increasing `ΔE = E₁ - E₀` (`0 < E₀' < E₀`) strictly increases
`n₀* - n₁*`. -/
theorem antiferroOptimalEdgeImbalance_strictMono_fixed_E1 {N : ℕ} (hN : 3 ≤ N) {E₀ E₀' E₁ : ℝ}
    (hE₀' : 0 < E₀') (hlt : E₀' < E₀) (hE₁ : 0 < E₁) :
    2 * antiferroOptimalEdgeCount N E₀ E₁ - (N.choose 2 : ℝ) <
      2 * antiferroOptimalEdgeCount N E₀' E₁ - (N.choose 2 : ℝ) := by
  refine antiferroOptimalEdgeImbalance_strictMono hN ?_
  have h1 : 0 < E₀ + E₁ := add_pos (lt_trans hE₀' hlt) hE₁
  have h2 : 0 < E₀' + E₁ := add_pos hE₀' hE₁
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- For `0 < E₀ = E₁`, the integer edge-count minimum of `antiferroRegularBound` occurs iff
`|2 * n₀ - C(N, 2)| ≤ 1` (line 918). -/
theorem antiferroRegularBound_eq_params_min_iff_balanced {N : ℕ} (hN : 1 ≤ N) {J E₀ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (n₀ : ℕ) :
    |(2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ)| ≤ 1 ↔
      ∀ m : ℕ, antiferroRegularBound N J E₀ E₀ (n₀ : ℝ) ≤
        antiferroRegularBound N J E₀ E₀ (m : ℝ) := by
  have hsum : E₀ + E₀ ≠ 0 := ne_of_gt (add_pos hE₀ hE₀)
  have hopt : antiferroOptimalEdgeCount N E₀ E₀ = (N.choose 2 : ℝ) / 2 := by
    simp [antiferroOptimalEdgeCount]
  have hcoef_pos : 0 < 2 * J * (E₀ + E₀) / (N : ℝ) :=
    div_pos (mul_pos (mul_pos (by norm_num) hJ) (add_pos hE₀ hE₀)) (Nat.cast_pos.mpr hN)
  have hdiff_le : ∀ m : ℕ,
      (antiferroRegularBound N J E₀ E₀ (n₀ : ℝ) ≤ antiferroRegularBound N J E₀ E₀ (m : ℝ)) ↔
        ((2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ)) ^ 2 ≤
          ((2 : ℤ) * (m : ℤ) - (N.choose 2 : ℤ)) ^ 2 := fun m ↦ by
    rw [antiferroRegularBound_eq_completed_square hN J E₀ E₀ (n₀ : ℝ) hsum,
      antiferroRegularBound_eq_completed_square hN J E₀ E₀ (m : ℝ) hsum, hopt]
    simp only [add_le_add_iff_left, mul_le_mul_iff_right₀ hcoef_pos]
    have hsq_cast : ∀ k : ℕ, ((k : ℝ) - (N.choose 2 : ℝ) / 2) ^ 2 =
        ((((2 : ℤ) * (k : ℤ) - (N.choose 2 : ℤ)) ^ 2 : ℤ) : ℝ) / 4 := fun k ↦ by
      push_cast; ring
    rw [hsq_cast n₀, hsq_cast m, div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Iff.rfl
  simp_rw [hdiff_le]
  constructor
  · intro hbal m
    have hd1_sq : ((2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ)) ^ 2 ≤ 1 := by
      have : -(1 : ℤ) ≤ (2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ) ∧
          (2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ) ≤ 1 := abs_le.mp hbal
      nlinarith
    rcases Int.even_or_odd (N.choose 2 : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h0 : (2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ) = 0 := by
        have hpar : (2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ) = 2 * ((n₀ : ℤ) - k) := by omega
        rw [hpar] at hd1_sq
        have : (n₀ : ℤ) - k = 0 := by nlinarith
        omega
      rw [h0]; norm_num; exact sq_nonneg _
    · have hm_nz : (2 : ℤ) * (m : ℤ) - (N.choose 2 : ℤ) ≠ 0 := by omega
      have hm_sq : (1 : ℤ) ≤ ((2 : ℤ) * (m : ℤ) - (N.choose 2 : ℤ)) ^ 2 := by
        have : 1 ≤ |(2 : ℤ) * (m : ℤ) - (N.choose 2 : ℤ)| := Int.one_le_abs hm_nz
        nlinarith [sq_abs ((2 : ℤ) * (m : ℤ) - (N.choose 2 : ℤ))]
      omega
  · intro hmin
    have hhalf := hmin (N.choose 2 / 2)
    have hbound : ((2 : ℤ) * ((N.choose 2 / 2 : ℕ) : ℤ) - (N.choose 2 : ℤ)) ^ 2 ≤ 1 := by
      have hdiv : 2 * (N.choose 2 / 2) ≤ N.choose 2 ∧ N.choose 2 ≤ 2 * (N.choose 2 / 2) + 1 :=
        ⟨Nat.mul_div_le _ 2, by omega⟩
      have h1 : -(1 : ℤ) ≤ (2 : ℤ) * ((N.choose 2 / 2 : ℕ) : ℤ) - (N.choose 2 : ℤ) ∧
          (2 : ℤ) * ((N.choose 2 / 2 : ℕ) : ℤ) - (N.choose 2 : ℤ) ≤ 1 := by omega
      nlinarith
    have hd_sq : ((2 : ℤ) * (n₀ : ℤ) - (N.choose 2 : ℤ)) ^ 2 ≤ 1 := le_trans hhalf hbound
    rw [abs_le]; constructor <;> nlinarith

/-- Global integer-edge regular lower bound for `0 < E₀ = E₁` (`1 ≤ N`, `0 < J`). -/
theorem isingGraphEnergy_antiferro_eq_params_ge {N : ℕ} (hN : 1 ≤ N) {J E₀ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (G : SimpleGraph (Fin N)) :
    antiferroRegularBound N J E₀ E₀ (N.choose 2 / 2 : ℕ) ≤ isingGraphEnergy J E₀ E₀ G := by
  have hle_n : Nat.card G.edgeSet ≤ N.choose 2 := by
    have h := natCard_edgeSet_add_compl G; omega
  have h1 : antiferroRegularBound N J E₀ E₀ (N.choose 2 / 2 : ℕ) ≤
      antiferroRegularBound N J E₀ E₀ (Nat.card G.edgeSet : ℝ) := by
    refine ((antiferroRegularBound_eq_params_min_iff_balanced hN hJ hE₀
      (N.choose 2 / 2)).mp ?_) (Nat.card G.edgeSet)
    rw [abs_le]; omega
  have h2 := isingGraphEnergy_antiferro_ge_regular_bound hN hJ hE₀ hE₀ G rfl
  rw [antiferroRegularBound_nat J E₀ E₀ hle_n] at h1
  linarith

/-- When `0 < E₀ = E₁` and `C(N, 2)` is even, the lower bound is attained iff `G` has half the
edges and is regular (`line 918`). -/
theorem isingGraphEnergy_antiferro_eq_params_min_iff {N : ℕ} (hN : 1 ≤ N) {J E₀ : ℝ}
    (hJ : 0 < J) (hE₀ : 0 < E₀) (heven : Even (N.choose 2)) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] :
    isingGraphEnergy J E₀ E₀ G = antiferroRegularBound N J E₀ E₀ (N.choose 2 / 2 : ℕ) ↔
      2 * Nat.card G.edgeSet = N.choose 2 ∧ ∃ d : ℕ, G.IsRegularOfDegree d := by
  have hle_n : Nat.card G.edgeSet ≤ N.choose 2 := by
    have h := natCard_edgeSet_add_compl G; omega
  have hsum : E₀ + E₀ ≠ 0 := ne_of_gt (add_pos hE₀ hE₀)
  have hopt : antiferroOptimalEdgeCount N E₀ E₀ = (N.choose 2 : ℝ) / 2 := by
    simp [antiferroOptimalEdgeCount]
  have hcoef_pos : 0 < 2 * J * (E₀ + E₀) / (N : ℝ) :=
    div_pos (mul_pos (mul_pos (by norm_num) hJ) (add_pos hE₀ hE₀)) (Nat.cast_pos.mpr hN)
  have hhalf_eq : ((N.choose 2 / 2 : ℕ) : ℝ) = (N.choose 2 : ℝ) / 2 := by
    rcases heven with ⟨k, hk⟩
    have : N.choose 2 / 2 = k := by omega
    rw [this, hk]; push_cast; ring
  have hopt_val : antiferroRegularBound N J E₀ E₀ (N.choose 2 / 2 : ℕ) =
      antiferroRegularBound N J E₀ E₀ (antiferroOptimalEdgeCount N E₀ E₀) := by
    rw [hhalf_eq, hopt]
  have h1 := antiferroRegularBound_optimal_le hN (le_of_lt hJ) hE₀ hE₀ (Nat.card G.edgeSet : ℝ)
  have h2 := isingGraphEnergy_antiferro_ge_regular_bound hN hJ hE₀ hE₀ G rfl
  rw [antiferroRegularBound_nat J E₀ E₀ hle_n] at h1
  rw [hopt_val]
  constructor
  · intro heq
    have hb1 : antiferroRegularBound N J E₀ E₀ (Nat.card G.edgeSet : ℝ) =
        antiferroRegularBound N J E₀ E₀ (antiferroOptimalEdgeCount N E₀ E₀) := by
      rw [antiferroRegularBound_nat J E₀ E₀ hle_n]; linarith
    have hb2 : isingGraphEnergy J E₀ E₀ G =
        J * (2 * E₀ * (Nat.card G.edgeSet : ℝ) ^ 2 / (N : ℝ) +
            2 * E₀ * ((N.choose 2 - Nat.card G.edgeSet : ℕ) : ℝ) ^ 2 / (N : ℝ)) -
          J * (E₀ * (Nat.card G.edgeSet : ℝ) +
            E₀ * ((N.choose 2 - Nat.card G.edgeSet : ℕ) : ℝ)) := by linarith
    rw [antiferroRegularBound_eq_completed_square hN J E₀ E₀ _ hsum] at hb1
    have hsq : ((Nat.card G.edgeSet : ℝ) - antiferroOptimalEdgeCount N E₀ E₀) ^ 2 = 0 := by
      have hmul : (2 * J * (E₀ + E₀) / (N : ℝ)) *
          ((Nat.card G.edgeSet : ℝ) - antiferroOptimalEdgeCount N E₀ E₀) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hcoef_pos)
    have hedgeR : (Nat.card G.edgeSet : ℝ) = (N.choose 2 : ℝ) / 2 := by
      linarith [sq_eq_zero_iff.mp hsq, hopt]
    have hedge : 2 * Nat.card G.edgeSet = N.choose 2 := by
      exact_mod_cast (by linarith : (2 : ℝ) * (Nat.card G.edgeSet : ℝ) = (N.choose 2 : ℝ))
    exact ⟨hedge, (isingGraphEnergy_antiferro_eq_regular_bound_iff hN hJ hE₀ hE₀ G rfl).mp hb2⟩
  · rintro ⟨hedge, hreg⟩
    have hb2 := (isingGraphEnergy_antiferro_eq_regular_bound_iff hN hJ hE₀ hE₀ G rfl).mpr hreg
    rw [← antiferroRegularBound_nat J E₀ E₀ hle_n] at hb2
    have hnat : (Nat.card G.edgeSet : ℝ) = antiferroOptimalEdgeCount N E₀ E₀ := by
      rw [hopt]
      have hR : (2 : ℝ) * (Nat.card G.edgeSet : ℝ) = (N.choose 2 : ℝ) := by exact_mod_cast hedge
      linarith
    rw [hb2, hnat]

end Papers.arxiv_2509_08296
