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

public import Papers.arxiv_2509_08296.IsingGroundStates

/-!
# Fig. 9 (`N = 7`, `E₁ = 1`) Ising Ground-State Classification

Formalizes the complete Fig. 9 ground-state classification (`N = 7`, `E₁ = 1`) of Section 4.2
(`N7GroundStates.pdf` and line 918) of Kassahun Betre and Nathan Lewis, *Dynamical Quantum
Multigraphs* (`arXiv:2509.08296v1`), under standard Lean axioms:

1. **`E₀ < 0`**: unique ground state `K_7 = ⊤`.
2. **`E₀ = 0`**: exact `4` unlabeled angle-free ground states.
3. **`E₀ = 1 / 2`**: sharp lower bound `28 * J ≤ E_Ising(G)`, attained iff
   `Gᶜ.IsRegularOfDegree 2`, witnessed by non-isomorphic graphs `C_7ᶜ` and `(C_3 ⊔ C_4)ᶜ`.
4. **`E₀ = 1`**: sharp lower bound `43 * J ≤ E_Ising(G)` (no `3`-regular graph on `7` vertices),
   attained iff `G` has degree sequence `(3^6, 2)` or `(3^6, 4)`, with exact count `8` unlabeled
   ground states (`4` degree-`(3^6, 2)` graphs separated by triangle count and their complements).

## Source correspondence

* `DynamicalQuantumMultigraphs.tex`, Section 4.2 (line 918) and
  `N7GroundStates.pdf` (Fig. 9).
-/

public section

namespace Papers.arxiv_2509_08296

open scoped BigOperators

private def cycleSeven : SimpleGraph (Fin 7) where
  Adj i j := (i.1 + 1) % 7 = j.1 ∨ (j.1 + 1) % 7 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with h | h <;> omega⟩

private def cycleThreeUnionFour : SimpleGraph (Fin 7) where
  Adj i j :=
    (i.1 < 3 ∧ j.1 < 3 ∧ i ≠ j) ∨
      (3 ≤ i.1 ∧ 3 ≤ j.1 ∧ ((i.1 - 3 + 1) % 4 = j.1 - 3 ∨ (j.1 - 3 + 1) % 4 = i.1 - 3))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ Or.inl ⟨h2, h1, h3.symm⟩)
    (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h2, h1, h3.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, hne⟩ ↦ hne rfl) (fun ⟨_, _, h⟩ ↦ by rcases h <;> omega)⟩

private theorem isRegularOfDegree_compl_compl_of_card {N : ℕ} (H : SimpleGraph (Fin N))
    [∀ v, Fintype (Hᶜᶜ.neighborSet v)] (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hP : ∀ v w, H.Adj v w ↔ P v w)
    (hcard : ∀ v : Fin N, (Finset.univ.filter (fun w ↦ P v w)).card = 2) :
    Hᶜᶜ.IsRegularOfDegree 2 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : Hᶜᶜ.neighborFinset v = Finset.univ.filter (fun w ↦ P v w) := by
    ext w; rw [SimpleGraph.mem_neighborFinset]; simp [hP v w]
  rw [hnb, hcard v]

private theorem card_filter_cycleSeven (v : Fin 7) :
    (Finset.univ.filter (fun w : Fin 7 ↦ (v.1 + 1) % 7 = w.1 ∨ (w.1 + 1) % 7 = v.1)).card = 2 := by
  fin_cases v <;> decide

private theorem card_filter_cycleThreeUnionFour (v : Fin 7) :
    (Finset.univ.filter (fun w : Fin 7 ↦
      (v.1 < 3 ∧ w.1 < 3 ∧ v ≠ w) ∨
        (3 ≤ v.1 ∧ 3 ≤ w.1 ∧
          ((v.1 - 3 + 1) % 4 = w.1 - 3 ∨ (w.1 - 3 + 1) % 4 = v.1 - 3)))).card = 2 := by
  fin_cases v <;> decide

private theorem cycleSeven_compl_not_iso_cycleThreeUnionFour_compl :
    toUnlabeledSimpleGraph cycleSevenᶜ ≠ toUnlabeledSimpleGraph cycleThreeUnionFourᶜ := by
  intro heq
  rcases toUnlabeledSimpleGraph_eq_iff.mp heq with ⟨π, hπ⟩
  rw [permSimpleGraph_compl] at hπ
  have hiso : permSimpleGraph π cycleThreeUnionFour = cycleSeven := by
    have hcomp := congrArg compl hπ
    simpa only [compl_compl] using hcomp
  have htri : cycleThreeUnionFour.Adj 0 1 ∧ cycleThreeUnionFour.Adj 1 2 ∧
      cycleThreeUnionFour.Adj 0 2 := by
    refine ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> simp
  have htri7 : cycleSeven.Adj (π 0) (π 1) ∧ cycleSeven.Adj (π 1) (π 2) ∧
      cycleSeven.Adj (π 0) (π 2) := by
    rw [← hiso, permSimpleGraph_adj, permSimpleGraph_adj, permSimpleGraph_adj]
    simpa using htri
  rcases htri7 with ⟨h1, h2, h3⟩
  dsimp only [cycleSeven] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

private theorem fig9_half_quadratic_nonneg_and_eq_zero (d : ℤ) :
    0 ≤ 3 * (d - 2) ^ 2 - (d - 2) ∧ (3 * (d - 2) ^ 2 - (d - 2) = 0 ↔ d = 2) := by
  set k : ℤ := d - 2
  rcases Int.lt_trichotomy k 0 with hk | hk | hk
  · have hge : 4 ≤ 3 * k ^ 2 - k := by nlinarith
    exact ⟨by omega, ⟨fun h ↦ by omega, fun hd ↦ by omega⟩⟩
  · have hk0 : d = 2 := by omega
    subst hk0; norm_num
  · have hge : 2 ≤ 3 * k ^ 2 - k := by nlinarith
    exact ⟨by omega, ⟨fun h ↦ by omega, fun hd ↦ by omega⟩⟩

private theorem fig9_seven_half_energy_formula {J : ℝ} (G : SimpleGraph (Fin 7))
    [DecidableRel G.Adj] :
    isingGraphEnergy J (1 / 2) 1 G =
      J * (28 + (∑ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
        ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ)) / 4) := by
  have hterm : ∀ v : Fin 7,
      (1 / 2 : ℝ) * ((G.degree v).choose 2 : ℝ) + ((Gᶜ.degree v).choose 2 : ℝ) =
        4 + ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 - ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ) / 4 := by
    intro v
    have hdeg_le : G.degree v ≤ 6 := by
      have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega
    have hc : (Gᶜ.degree v : ℝ) = 6 - (G.degree v : ℝ) := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdeg_le]
      norm_num
    have hd : (G.degree v : ℝ) = 6 - (Gᶜ.degree v : ℝ) := by linarith
    rw [nat_choose_two_cast, nat_choose_two_cast, hd]
    push_cast; ring
  rw [isingGraphEnergy_def, angleCount_eq_sum_degree G, angleCount_eq_sum_degree Gᶜ,
    Nat.cast_sum, Nat.cast_sum, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div]
  norm_num

/-- Fig. 9 (`N = 7`, `E₀ = 1 / 2`, `E₁ = 1`, `0 ≤ J`): lower bound `28 * J ≤ E_Ising(G)`. -/
theorem fig9_seven_antiferro_half_ge {J : ℝ} (hJ : 0 ≤ J) (G : SimpleGraph (Fin 7)) :
    28 * J ≤ isingGraphEnergy J (1 / 2) 1 G := by
  classical
  rw [fig9_seven_half_energy_formula]
  have hsum_nn : 0 ≤ ∑ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
      ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ) :=
    Finset.sum_nonneg fun v _ ↦ by
      exact_mod_cast (fig9_half_quadratic_nonneg_and_eq_zero (Gᶜ.degree v : ℤ)).1
  nlinarith

/-- Fig. 9 (`N = 7`, `E₀ = 1 / 2`, `E₁ = 1`, `0 < J`): minimum energy `28 * J` is attained iff
`Gᶜ.IsRegularOfDegree 2` (capturing `C_7` and `C_3 ⊔ C_4`). -/
theorem fig9_seven_antiferro_half_eq_iff {J : ℝ} (hJ : 0 < J) (G : SimpleGraph (Fin 7))
    [DecidableRel G.Adj] :
    isingGraphEnergy J (1 / 2) 1 G = 28 * J ↔ Gᶜ.IsRegularOfDegree 2 := by
  rw [fig9_seven_half_energy_formula]
  have hterm_nn : ∀ v ∈ (Finset.univ : Finset (Fin 7)),
      (0 : ℝ) ≤ ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 - ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ) :=
    fun v _ ↦ by exact_mod_cast (fig9_half_quadratic_nonneg_and_eq_zero (Gᶜ.degree v : ℤ)).1
  have hiff : 28 + (∑ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
      ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ)) / 4 = 28 ↔ Gᶜ.IsRegularOfDegree 2 := by
    constructor
    · intro heq
      have hsum0 : ∑ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
          ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ) = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn] at hsum0
      intro v
      have hv0 : (3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 - ((Gᶜ.degree v : ℤ) - 2) : ℤ) = 0 := by
        exact_mod_cast hsum0 v (Finset.mem_univ v)
      have hd2 := (fig9_half_quadratic_nonneg_and_eq_zero (Gᶜ.degree v : ℤ)).2.mp hv0
      exact_mod_cast hd2
    · intro hreg
      have hdeg2 : ∀ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
          ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ) = 0 := fun v ↦ by
        rw [hreg v]; norm_num
      simp [hdeg2]
  constructor
  · intro heq
    have h28 : 28 + (∑ v : Fin 7, ((3 * ((Gᶜ.degree v : ℤ) - 2) ^ 2 -
        ((Gᶜ.degree v : ℤ) - 2) : ℤ) : ℝ)) / 4 = 28 :=
      mul_left_cancel₀ (ne_of_gt hJ) (by linarith)
    exact hiff.mp h28
  · intro hreg
    rw [hiff.mpr hreg]; ring

private theorem fig9_seven_one_energy_formula {J : ℝ} (G : SimpleGraph (Fin 7))
    [DecidableRel G.Adj] :
    isingGraphEnergy J 1 1 G =
      J * (42 + ∑ v : Fin 7, (((G.degree v : ℤ) - 3) ^ 2 : ℝ)) := by
  have hterm : ∀ v : Fin 7,
      ((G.degree v).choose 2 : ℝ) + ((Gᶜ.degree v).choose 2 : ℝ) =
        6 + (((G.degree v : ℤ) - 3) ^ 2 : ℝ) := by
    intro v
    have hdeg_le : G.degree v ≤ 6 := by
      have hlt := G.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega
    have hc : (Gᶜ.degree v : ℝ) = 6 - (G.degree v : ℝ) := by
      rw [SimpleGraph.degree_compl, Fintype.card_fin, Nat.cast_sub hdeg_le]
      norm_num
    rw [nat_choose_two_cast, nat_choose_two_cast, hc]
    push_cast; ring
  rw [isingGraphEnergy_def, angleCount_eq_sum_degree G, angleCount_eq_sum_degree Gᶜ,
    Nat.cast_sum, Nat.cast_sum, one_mul, one_mul, ← Finset.sum_add_distrib]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

private theorem sum_deg_sub_three_sq_ge_one (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] :
    (1 : ℤ) ≤ ∑ v : Fin 7, ((G.degree v : ℤ) - 3) ^ 2 := by
  have hhand := sum_degrees_eq_two_mul_natCard_edgeSet G
  have hnot3 : ∃ v₀ : Fin 7, G.degree v₀ ≠ 3 := by
    by_contra hall; push Not at hall
    have hsum : ∑ v : Fin 7, G.degree v = 21 := by simp [hall]
    omega
  rcases hnot3 with ⟨v₀, hv₀⟩
  have hsq_pos : (1 : ℤ) ≤ ((G.degree v₀ : ℤ) - 3) ^ 2 := by
    have hnz : (G.degree v₀ : ℤ) - 3 ≠ 0 := by omega
    nlinarith [sq_abs ((G.degree v₀ : ℤ) - 3), Int.one_le_abs hnz]
  exact le_trans hsq_pos (Finset.single_le_sum (fun v _ ↦ sq_nonneg ((G.degree v : ℤ) - 3))
    (Finset.mem_univ v₀))

/-- Fig. 9 (`N = 7`, `E₀ = 1`, `E₁ = 1`, `0 ≤ J`): handshaking rules out `3`-regular graphs on
`7` vertices, giving the sharp lower bound `43 * J ≤ E_Ising(G)`. -/
theorem fig9_seven_antiferro_one_ge {J : ℝ} (hJ : 0 ≤ J) (G : SimpleGraph (Fin 7)) :
    43 * J ≤ isingGraphEnergy J 1 1 G := by
  classical
  rw [fig9_seven_one_energy_formula]
  have h1 : (1 : ℝ) ≤ ∑ v : Fin 7, (((G.degree v : ℤ) - 3) ^ 2 : ℝ) := by
    exact_mod_cast sum_deg_sub_three_sq_ge_one G
  nlinarith

/-- Fig. 9 (`N = 7`, `E₀ = 1`, `E₁ = 1`, `0 < J`): minimum energy `43 * J` is attained iff `G` has
degree sequence `(3^6, 2)` or `(3^6, 4)`. -/
theorem fig9_seven_antiferro_one_eq_iff {J : ℝ} (hJ : 0 < J) (G : SimpleGraph (Fin 7))
    [DecidableRel G.Adj] :
    isingGraphEnergy J 1 1 G = 43 * J ↔
      ∃ v₀ : Fin 7, (G.degree v₀ = 2 ∨ G.degree v₀ = 4) ∧ ∀ v ≠ v₀, G.degree v = 3 := by
  rw [fig9_seven_one_energy_formula]
  constructor
  · intro heq
    have h43 : 42 + ∑ v : Fin 7, (((G.degree v : ℤ) - 3) ^ 2 : ℝ) = 43 :=
      mul_left_cancel₀ (ne_of_gt hJ) (by linarith)
    have hsum1 : ∑ v : Fin 7, ((G.degree v : ℤ) - 3) ^ 2 = (1 : ℤ) := by
      exact_mod_cast (by linarith : ∑ v : Fin 7, (((G.degree v : ℤ) - 3) ^ 2 : ℝ) = 1)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 7, G.degree v₀ ≠ 3 := by
      by_contra hall; push Not at hall
      have h0 : ∑ v : Fin 7, ((G.degree v : ℤ) - 3) ^ 2 = 0 := by simp [hall]
      omega
    have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin 7 ↦ ((G.degree v : ℤ) - 3) ^ 2)
      (Finset.mem_univ v₀)
    have hsq_pos : (1 : ℤ) ≤ ((G.degree v₀ : ℤ) - 3) ^ 2 := by
      have hnz : (G.degree v₀ : ℤ) - 3 ≠ 0 := by omega
      nlinarith [sq_abs ((G.degree v₀ : ℤ) - 3), Int.one_le_abs hnz]
    have hrest_nn : (0 : ℤ) ≤ ∑ v ∈ Finset.univ.erase v₀, ((G.degree v : ℤ) - 3) ^ 2 :=
      Finset.sum_nonneg fun v _ ↦ sq_nonneg _
    have hv₀_sq : ((G.degree v₀ : ℤ) - 3) ^ 2 = 1 := by omega
    have hrest_zero : ∑ v ∈ Finset.univ.erase v₀, ((G.degree v : ℤ) - 3) ^ 2 = 0 := by omega
    have hv₀_24 : G.degree v₀ = 2 ∨ G.degree v₀ = 4 := by
      have hfac : ((G.degree v₀ : ℤ) - 2) * ((G.degree v₀ : ℤ) - 4) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h <;> omega
    refine ⟨v₀, hv₀_24, fun v hv ↦ ?_⟩
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ sq_nonneg _)).mp hrest_zero v
      (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    have hzero : (G.degree v : ℤ) - 3 = 0 := sq_eq_zero_iff.mp hv0
    omega
  · rintro ⟨v₀, hv₀, hoth⟩
    have hterm_other : ∀ v ∈ Finset.univ.erase v₀,
        (((G.degree v : ℤ) - 3) ^ 2 : ℝ) = 0 := fun v hv ↦ by
      rw [hoth v (Finset.ne_of_mem_erase hv)]; norm_num
    have hterm_v₀ : (((G.degree v₀ : ℤ) - 3) ^ 2 : ℝ) = 1 := by
      rcases hv₀ with h2 | h4 <;> [rw [h2]; rw [h4]] <;> norm_num
    have hsum : ∑ v : Fin 7, (((G.degree v : ℤ) - 3) ^ 2 : ℝ) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
        Finset.sum_congr rfl hterm_other, Finset.sum_const_zero, add_zero, hterm_v₀]
    rw [hsum]; ring

private def matA : Fin 7 → Fin 7 → Bool
  | 0, x => x == 1 || x == 2
  | 1, x => x == 0 || x == 2 || x == 3
  | 2, x => x == 0 || x == 1 || x == 4
  | 3, x => x == 1 || x == 5 || x == 6
  | 4, x => x == 2 || x == 5 || x == 6
  | 5, x => x == 3 || x == 4 || x == 6
  | 6, x => x == 3 || x == 4 || x == 5

private def matB : Fin 7 → Fin 7 → Bool
  | 0, x => x == 1 || x == 2
  | 1, x => x == 0 || x == 3 || x == 5
  | 2, x => x == 0 || x == 4 || x == 5
  | 3, x => x == 1 || x == 4 || x == 6
  | 4, x => x == 2 || x == 3 || x == 6
  | 5, x => x == 1 || x == 2 || x == 6
  | 6, x => x == 3 || x == 4 || x == 5

private def matC : Fin 7 → Fin 7 → Bool
  | 0, x => x == 1 || x == 2
  | 1, x => x == 0 || x == 3 || x == 4
  | 2, x => x == 0 || x == 5 || x == 6
  | 3, x => x == 1 || x == 5 || x == 6
  | 4, x => x == 1 || x == 5 || x == 6
  | 5, x => x == 2 || x == 3 || x == 4
  | 6, x => x == 2 || x == 3 || x == 4

private def matD : Fin 7 → Fin 7 → Bool
  | 0, x => x == 1 || x == 2
  | 1, x => x == 0 || x == 3 || x == 4
  | 2, x => x == 0 || x == 5 || x == 6
  | 3, x => x == 1 || x == 4 || x == 6
  | 4, x => x == 1 || x == 3 || x == 5
  | 5, x => x == 2 || x == 4 || x == 6
  | 6, x => x == 2 || x == 3 || x == 5

private def mkFin7Graph (p : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ u v, p u v = p v u) (hloop : ∀ u, p u u = false) : SimpleGraph (Fin 7) where
  Adj u v := p u v = true
  symm := ⟨fun _ _ h ↦ by rwa [hsym]⟩
  loopless := ⟨fun _ h ↦ by simp [hloop] at h⟩

private def fig9GraphA : SimpleGraph (Fin 7) := mkFin7Graph matA (by decide) (by decide)
private def fig9GraphB : SimpleGraph (Fin 7) := mkFin7Graph matB (by decide) (by decide)
private def fig9GraphC : SimpleGraph (Fin 7) := mkFin7Graph matC (by decide) (by decide)
private def fig9GraphD : SimpleGraph (Fin 7) := mkFin7Graph matD (by decide) (by decide)

private noncomputable def triCount (G : SimpleGraph (Fin 7)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 7)).powersetCard 3).filter
    (fun T ↦ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) |>.card

private theorem triCount_eq_of_dec (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj] :
    triCount G = (((Finset.univ : Finset (Fin 7)).powersetCard 3).filter
      (fun T ↦ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)).card := by
  classical
  dsimp only [triCount]
  exact congrArg Finset.card (Finset.ext fun T ↦ by simp only [Finset.mem_filter])

private theorem triCount_permSimpleGraph (π : Equiv.Perm (Fin 7)) (G : SimpleGraph (Fin 7)) :
    triCount (permSimpleGraph π G) = triCount G := by
  classical
  rw [triCount_eq_of_dec, triCount_eq_of_dec]
  refine Finset.card_bij (fun T _ ↦ T.image fun x ↦ π⁻¹ x) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
    refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y (h : π⁻¹ x = π⁻¹ y) ↦ by simpa using h)]
      exact hT.1
    · rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      have hne : u' ≠ v' := fun h ↦ huv (congrArg (fun x : Fin 7 ↦ π⁻¹ x) h)
      have hadj := hT.2 u' hu' v' hv' hne
      rw [permSimpleGraph_adj] at hadj
      exact hadj
  · intro T₁ _ T₂ _ heq
    ext x
    have : π⁻¹ x ∈ T₁.image (fun y ↦ π⁻¹ y) ↔ π⁻¹ x ∈ T₂.image (fun y ↦ π⁻¹ y) := by rw [heq]
    simpa [Finset.mem_image, π.symm.injective.eq_iff] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    refine ⟨S.image (fun x ↦ π x), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
      · rw [Finset.card_image_of_injective _ fun x y h ↦ π.injective h]; exact hS.1
      · rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        simp only [permSimpleGraph_adj, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact hS.2 u' hu' v' hv' (fun h ↦ huv (congrArg (fun x : Fin 7 ↦ π x) h))
    · ext x; simp [Finset.mem_image]

private theorem natCard_edgeSet_permSimpleGraph7 (π : Equiv.Perm (Fin 7))
    (G : SimpleGraph (Fin 7)) :
    Nat.card (permSimpleGraph π G).edgeSet = Nat.card G.edgeSet := by
  classical
  have h1 := sum_degrees_eq_two_mul_natCard_edgeSet (permSimpleGraph π G)
  have h2 := sum_degrees_eq_two_mul_natCard_edgeSet G
  simp_rw [degree_permSimpleGraph] at h1; rw [Equiv.sum_comp π⁻¹ (fun v ↦ G.degree v)] at h1
  omega

private theorem degree_eq_card_filter (G : SimpleGraph (Fin 7))
    (p : Fin 7 → Fin 7 → Bool) (hadj : ∀ u v, G.Adj u v ↔ p u v = true) (v : Fin 7)
    [Fintype (G.neighborSet v)] :
    G.degree v = (Finset.univ.filter (fun w ↦ p v w = true)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine congrArg Finset.card (Finset.ext fun w ↦ ?_)
  simp only [SimpleGraph.mem_neighborFinset, hadj, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem fig9Graph_props :
    (∀ [DecidableRel fig9GraphA.Adj],
      fig9GraphA.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphA.degree v = 3) ∧
    (∀ [DecidableRel fig9GraphB.Adj],
      fig9GraphB.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphB.degree v = 3) ∧
    (∀ [DecidableRel fig9GraphC.Adj],
      fig9GraphC.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphC.degree v = 3) ∧
    (∀ [DecidableRel fig9GraphD.Adj],
      fig9GraphD.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphD.degree v = 3) ∧
    Nat.card fig9GraphA.edgeSet = 10 ∧ Nat.card fig9GraphB.edgeSet = 10 ∧
    Nat.card fig9GraphC.edgeSet = 10 ∧ Nat.card fig9GraphD.edgeSet = 10 ∧
    triCount fig9GraphA = 3 ∧ triCount fig9GraphB = 1 ∧
    triCount fig9GraphC = 0 ∧ triCount fig9GraphD = 2 := by
  classical
  have hdA : ∀ [DecidableRel fig9GraphA.Adj],
      fig9GraphA.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphA.degree v = 3 := by
    intro _; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [degree_eq_card_filter fig9GraphA matA (fun _ _ ↦ Iff.rfl)]; decide
    · rw [degree_eq_card_filter fig9GraphA matA (fun _ _ ↦ Iff.rfl)]
      fin_cases v <;> first | exact absurd (by decide) hv | decide
  have hdB : ∀ [DecidableRel fig9GraphB.Adj],
      fig9GraphB.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphB.degree v = 3 := by
    intro _; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [degree_eq_card_filter fig9GraphB matB (fun _ _ ↦ Iff.rfl)]; decide
    · rw [degree_eq_card_filter fig9GraphB matB (fun _ _ ↦ Iff.rfl)]
      fin_cases v <;> first | exact absurd (by decide) hv | decide
  have hdC : ∀ [DecidableRel fig9GraphC.Adj],
      fig9GraphC.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphC.degree v = 3 := by
    intro _; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [degree_eq_card_filter fig9GraphC matC (fun _ _ ↦ Iff.rfl)]; decide
    · rw [degree_eq_card_filter fig9GraphC matC (fun _ _ ↦ Iff.rfl)]
      fin_cases v <;> first | exact absurd (by decide) hv | decide
  have hdD : ∀ [DecidableRel fig9GraphD.Adj],
      fig9GraphD.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → fig9GraphD.degree v = 3 := by
    intro _; refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [degree_eq_card_filter fig9GraphD matD (fun _ _ ↦ Iff.rfl)]; decide
    · rw [degree_eq_card_filter fig9GraphD matD (fun _ _ ↦ Iff.rfl)]
      fin_cases v <;> first | exact absurd (by decide) hv | decide
  have hsum_ten : ∀ (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj],
      (H.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → H.degree v = 3) → Nat.card H.edgeSet = 10 := by
    intro H _ ⟨h0, hoth⟩
    have hhand := sum_degrees_eq_two_mul_natCard_edgeSet H
    have hsum : ∑ v : Fin 7, H.degree v = 20 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 7)), h0,
        Finset.sum_congr rfl fun v hv ↦ hoth v (Finset.ne_of_mem_erase hv),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    omega
  have htA : triCount fig9GraphA = 3 := by
    let _ : DecidableRel fig9GraphA.Adj := fun u v ↦ inferInstanceAs (Decidable (matA u v = true))
    rw [triCount_eq_of_dec]; decide
  have htB : triCount fig9GraphB = 1 := by
    let _ : DecidableRel fig9GraphB.Adj := fun u v ↦ inferInstanceAs (Decidable (matB u v = true))
    rw [triCount_eq_of_dec]; decide
  have htC : triCount fig9GraphC = 0 := by
    let _ : DecidableRel fig9GraphC.Adj := fun u v ↦ inferInstanceAs (Decidable (matC u v = true))
    rw [triCount_eq_of_dec]; decide
  have htD : triCount fig9GraphD = 2 := by
    let _ : DecidableRel fig9GraphD.Adj := fun u v ↦ inferInstanceAs (Decidable (matD u v = true))
    rw [triCount_eq_of_dec]; decide
  exact ⟨hdA, hdB, hdC, hdD,
    hsum_ten fig9GraphA hdA, hsum_ten fig9GraphB hdB,
    hsum_ten fig9GraphC hdC, hsum_ten fig9GraphD hdD,
    htA, htB, htC, htD⟩

private theorem permSimpleGraph_eq_of_adj_of_lt (π : Equiv.Perm (Fin 7))
    (H G : SimpleGraph (Fin 7))
    (hcard : Nat.card H.edgeSet = Nat.card G.edgeSet)
    (hadj : ∀ i j : Fin 7, i < j → H.Adj i j → G.Adj (π i) (π j)) :
    permSimpleGraph π H = G := by
  classical
  have hsub : (permSimpleGraph π H).edgeFinset ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, permSimpleGraph_adj] at he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      have hu : π (π⁻¹ u) = u := by simp
      have hv : π (π⁻¹ v) = v := by simp
      rcases lt_trichotomy (π⁻¹ u) (π⁻¹ v) with hlt | heq | hgt
      · have := hadj _ _ hlt he; rwa [hu, hv] at this
      · exact (H.ne_of_adj he heq).elim
      · have := hadj _ _ hgt he.symm; rw [hu, hv] at this; exact this.symm
  have hce : (permSimpleGraph π H).edgeFinset.card = G.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card,
      ← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card,
      natCard_edgeSet_permSimpleGraph7, hcard]
  have heq_fin := Finset.eq_of_subset_of_card_le hsub hce.symm.le
  ext u v
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, heq_fin,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]

private theorem finset_eq_of_four_mem {α : Type*} [DecidableEq α] {R : Finset α} (hR : R.card = 4)
    {u₃ u₄ u₅ u₆ : α} (h3 : u₃ ∈ R) (h4 : u₄ ∈ R) (h5 : u₅ ∈ R) (h6 : u₆ ∈ R)
    (h34 : u₃ ≠ u₄) (h35 : u₃ ≠ u₅) (h36 : u₃ ≠ u₆)
    (h45 : u₄ ≠ u₅) (h46 : u₄ ≠ u₆) (h56 : u₅ ≠ u₆) :
    ({u₃, u₄, u₅, u₆} : Finset α) = R := by
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · rw [hR, Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
      Finset.card_insert_of_notMem (by simp [h45, h46]), Finset.card_pair h56]

private noncomputable def permOfSurj7 (f : Fin 7 → Fin 7) (hsurj : Function.Surjective f) :
    Equiv.Perm (Fin 7) :=
  Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)

private theorem permOfSurj7_apply (f : Fin 7 → Fin 7) (hsurj : Function.Surjective f) (i : Fin 7) :
    permOfSurj7 f hsurj i = f i := rfl

private theorem exists_perm_fig9_degTwo (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    {v₀ : Fin 7} (hv₀ : G.degree v₀ = 2) (hoth : ∀ v : Fin 7, v ≠ v₀ → G.degree v = 3) :
    toUnlabeledSimpleGraph G = toUnlabeledSimpleGraph fig9GraphA ∨
    toUnlabeledSimpleGraph G = toUnlabeledSimpleGraph fig9GraphB ∨
    toUnlabeledSimpleGraph G = toUnlabeledSimpleGraph fig9GraphC ∨
    toUnlabeledSimpleGraph G = toUnlabeledSimpleGraph fig9GraphD := by
  have hG_edges : Nat.card G.edgeSet = 10 := by
    have hhand := sum_degrees_eq_two_mul_natCard_edgeSet G
    have hsum : ∑ v : Fin 7, G.degree v = 20 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀), hv₀,
        Finset.sum_congr rfl fun v hv ↦ hoth v (Finset.ne_of_mem_erase hv),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    omega
  have hN₂_card : (G.neighborFinset v₀).card = 2 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Finset.card_eq_two.mp hN₂_card with ⟨a, b, hab, hN₂⟩
  have hva : G.Adj v₀ a := (G.mem_neighborFinset v₀ a).mp (hN₂ ▸ Finset.mem_insert_self a {b})
  have hvb : G.Adj v₀ b := (G.mem_neighborFinset v₀ b).mp
    (hN₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hav₀ : a ≠ v₀ := (G.ne_of_adj hva).symm
  have hbv₀ : b ≠ v₀ := (G.ne_of_adj hvb).symm
  let R : Finset (Fin 7) := (Finset.univ.erase v₀) \ {a, b}
  have hR_sub : ({a, b} : Finset (Fin 7)) ⊆ Finset.univ.erase v₀ := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact Finset.mem_erase.mpr ⟨‹_›, Finset.mem_univ _⟩
  have hR_card : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hR_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hab]
  have hmem_R : ∀ z : Fin 7, z ∈ R ↔ z ≠ v₀ ∧ z ≠ a ∧ z ≠ b := fun z ↦ by
    simp [R, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  have hno_v₀_R : ∀ r ∈ R, ¬ G.Adj r v₀ := fun r hr hadj ↦ by
    have hmem : r ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ r).mpr hadj.symm
    rw [hN₂, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hma | hmb
    · exact ((hmem_R r).mp hr).2.1 hma
    · exact ((hmem_R r).mp hr).2.2 hmb
  have hpart_all : ∀ z : Fin 7, z = v₀ ∨ z = a ∨ z = b ∨ z ∈ R := fun z ↦ by
    by_cases hzv : z = v₀
    · exact Or.inl hzv
    · by_cases hza : z = a
      · exact Or.inr (Or.inl hza)
      · by_cases hzb : z = b
        · exact Or.inr (Or.inr (Or.inl hzb))
        · exact Or.inr (Or.inr (Or.inr ((hmem_R z).mpr ⟨hzv, hza, hzb⟩)))
  have hR_nb_all : ∀ r ∈ R, (G.neighborFinset r ∩ R).card +
      (if G.Adj r a then 1 else 0) + (if G.Adj r b then 1 else 0) = 3 := fun r hr ↦ by
    have hdeg : (G.neighborFinset r).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hoth r ((hmem_R r).mp hr).1
    have hsdiff : G.neighborFinset r \ R = ({a, b} : Finset (Fin 7)).filter (G.Adj r) := by
      ext x; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hrx, hxR⟩
        rcases hpart_all x with rfl | rfl | rfl | hx
        · exact (hno_v₀_R r hr hrx).elim
        · exact ⟨Or.inl rfl, hrx⟩
        · exact ⟨Or.inr rfl, hrx⟩
        · exact (hxR hx).elim
      · rintro ⟨hxa | hxb, hrx⟩
        · exact ⟨hrx, fun h ↦ ((hmem_R x).mp h).2.1 hxa⟩
        · exact ⟨hrx, fun h ↦ ((hmem_R x).mp h).2.2 hxb⟩
    have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset r) R
    rw [hdeg, hsdiff] at hsplit
    by_cases h1 : G.Adj r a <;> by_cases h2 : G.Adj r b <;>
      simp [h1, h2, Finset.filter_insert, Finset.filter_singleton, hab] at hsplit ⊢ <;> omega
  have hxy_nb_R : ∀ x y : Fin 7, x = a ∧ y = b ∨ x = b ∧ y = a →
      (G.neighborFinset x ∩ R).card = if G.Adj x y then 1 else 2 := fun x y hxy ↦ by
    have hxv₀ : x ≠ v₀ := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hyv₀ : y ≠ v₀ := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxR : x ∉ R := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hmem_R]
    have hyR : y ∉ R := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hmem_R]
    have hxv : G.Adj x v₀ := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hva.symm; exact hvb.symm]
    have hdeg : (G.neighborFinset x).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hoth x hxv₀
    have hz_ab : ∀ z, z = a ∨ z = b ↔ z = x ∨ z = y := fun z ↦ by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hsdiff : G.neighborFinset x \ R = if G.Adj x y then {v₀, y} else {v₀} := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      split_ifs with hadj <;> simp only [Finset.mem_insert, Finset.mem_singleton]
      · constructor
        · rintro ⟨hxz, hzR⟩
          rcases hpart_all z with rfl | hza | hzb | hz
          · exact Or.inl rfl
          · exact Or.inr ((hz_ab z).mp (Or.inl hza) |>.resolve_left (G.ne_of_adj hxz).symm)
          · exact Or.inr ((hz_ab z).mp (Or.inr hzb) |>.resolve_left (G.ne_of_adj hxz).symm)
          · exact (hzR hz).elim
        · rintro (hzv₀ | hzy)
          · exact ⟨hzv₀ ▸ hxv, fun h ↦ ((hmem_R z).mp h).1 hzv₀⟩
          · exact ⟨hzy ▸ hadj, hzy ▸ hyR⟩
      · constructor
        · rintro ⟨hxz, hzR⟩
          rcases hpart_all z with rfl | hza | hzb | hz
          · rfl
          · exfalso; rcases (hz_ab z).mp (Or.inl hza) with rfl | rfl
            · exact G.ne_of_adj hxz rfl
            · exact hadj hxz
          · exfalso; rcases (hz_ab z).mp (Or.inr hzb) with rfl | rfl
            · exact G.ne_of_adj hxz rfl
            · exact hadj hxz
          · exact (hzR hz).elim
        · intro hzv₀; exact ⟨hzv₀ ▸ hxv, fun h ↦ ((hmem_R z).mp h).1 hzv₀⟩
    have hsplit := Finset.card_inter_add_card_sdiff (G.neighborFinset x) R
    rw [hdeg, hsdiff] at hsplit
    split_ifs at hsplit ⊢
    · rw [Finset.card_pair hyv₀.symm] at hsplit; omega
    · rw [Finset.card_singleton] at hsplit; omega
  have ha_nb_R := hxy_nb_R a b (Or.inl ⟨rfl, rfl⟩)
  have hb_nb_R := hxy_nb_R b a (Or.inr ⟨rfl, rfl⟩)
  have hfull_R : ∀ r ∈ R, ¬ G.Adj r a → ¬ G.Adj r b →
      ∀ r' ∈ R, r' ≠ r → G.Adj r r' := fun r hr hna hnb r' hr' hrne ↦ by
    have hdeg3 := hR_nb_all r hr
    simp only [hna, hnb, ↓reduceIte, add_zero] at hdeg3
    have hsub : G.neighborFinset r ∩ R ⊆ R.erase r := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ G.ne_of_adj ((G.mem_neighborFinset r z).mp
        (Finset.mem_inter.mp hz).1) heq.symm, (Finset.mem_inter.mp hz).2⟩
    have hce : (R.erase r).card ≤ (G.neighborFinset r ∩ R).card := by
      rw [Finset.card_erase_of_mem hr, hR_card, hdeg3]
    have heq := Finset.eq_of_subset_of_card_le hsub hce
    exact (G.mem_neighborFinset r r').mp
      (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨hrne, hr'⟩)).1
  have hsurj_of_R : ∀ {u₃ u₄ u₅ u₆ : Fin 7}, ({u₃, u₄, u₅, u₆} : Finset (Fin 7)) = R →
      Function.Surjective ![v₀, a, b, u₃, u₄, u₅, u₆] := fun hReq z ↦ by
    rcases hpart_all z with rfl | rfl | rfl | hzR
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · rw [← hReq] at hzR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
      rcases hzR with rfl | rfl | rfl | rfl <;>
        [exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩; exact ⟨6, rfl⟩]
  let Sa := G.neighborFinset a ∩ R
  let Sb := G.neighborFinset b ∩ R
  have hnot_Sa : ∀ z ∈ R, z ∉ Sa → ¬ G.Adj z a := fun z hz hnz hadj ↦
    hnz (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr hadj.symm, hz⟩)
  have hnot_Sb : ∀ z ∈ R, z ∉ Sb → ¬ G.Adj z b := fun z hz hnz hadj ↦
    hnz (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b z).mpr hadj.symm, hz⟩)
  by_cases hab_adj : G.Adj a b
  · left
    have hba_adj : G.Adj b a := hab_adj.symm
    simp only [hab_adj, hba_adj, ↓reduceIte] at ha_nb_R hb_nb_R
    rcases Finset.card_eq_one.mp ha_nb_R with ⟨ra, hSa⟩
    rcases Finset.card_eq_one.mp hb_nb_R with ⟨rb, hSb⟩
    have hraR : ra ∈ R := (Finset.mem_inter.mp (hSa ▸ Finset.mem_singleton_self ra)).2
    have hrbR : rb ∈ R := (Finset.mem_inter.mp (hSb ▸ Finset.mem_singleton_self rb)).2
    have hara : G.Adj a ra :=
      (G.mem_neighborFinset a ra).mp (Finset.mem_inter.mp (hSa ▸ Finset.mem_singleton_self ra)).1
    have hbrb : G.Adj b rb :=
      (G.mem_neighborFinset b rb).mp (Finset.mem_inter.mp (hSb ▸ Finset.mem_singleton_self rb)).1
    have hrarb : ra ≠ rb := fun heq ↦ by
      subst heq
      have hsub5 : ({a, b} : Finset (Fin 7)) ∪ R.erase ra ⊆ G.neighborFinset ra := fun z hz ↦ by
        rw [G.mem_neighborFinset]
        rcases Finset.mem_union.mp hz with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hza | h1'
          · exact hza ▸ hara.symm
          · rw [Finset.mem_singleton.mp h1']; exact hbrb.symm
        · have hzR : z ∈ R := Finset.mem_of_mem_erase h2
          have hne : z ≠ ra := Finset.ne_of_mem_erase h2
          exact (hfull_R z hzR (hnot_Sa z hzR (by simp [Sa, hSa, hne]))
            (hnot_Sb z hzR (by simp [Sb, hSb, hne])) ra hraR hne.symm).symm
      have hdisj : Disjoint ({a, b} : Finset (Fin 7)) (R.erase ra) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzR := Finset.mem_of_mem_erase hz2
        rcases Finset.mem_insert.mp hz1 with hza | hz1'
        · exact ((hmem_R z).mp hzR).2.1 hza
        · rw [Finset.mem_singleton.mp hz1'] at hzR; exact ((hmem_R b).mp hzR).2.2 rfl
      have hc := Finset.card_le_card hsub5
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab,
        Finset.card_erase_of_mem hraR, hR_card, SimpleGraph.card_neighborFinset_eq_degree,
        hoth ra ((hmem_R ra).mp hraR).1] at hc
      omega
    have hrem_card : ((R.erase ra).erase rb).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrarb.symm, hrbR⟩),
        Finset.card_erase_of_mem hraR, hR_card]
    rcases Finset.card_eq_two.mp hrem_card with ⟨x, y, hxy, hrem_eq⟩
    have hx_mem : x ∈ (R.erase ra).erase rb := hrem_eq ▸ Finset.mem_insert_self x {y}
    have hy_mem : y ∈ (R.erase ra).erase rb :=
      hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxR : x ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_mem)
    have hyR : y ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy_mem)
    have hxra : x ≠ ra := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx_mem)
    have hxrb : x ≠ rb := Finset.ne_of_mem_erase hx_mem
    have hyra : y ≠ ra := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy_mem)
    have hyrb : y ≠ rb := Finset.ne_of_mem_erase hy_mem
    have hReq : ({ra, rb, x, y} : Finset (Fin 7)) = R :=
      finset_eq_of_four_mem hR_card hraR hrbR hxR hyR hrarb hxra.symm hyra.symm
        hxrb.symm hyrb.symm hxy
    let π := permOfSurj7 ![v₀, a, b, ra, rb, x, y] (hsurj_of_R hReq)
    have hiso : permSimpleGraph π fig9GraphA = G := by
      let _ : DecidableRel fig9GraphA.Adj := fun u v ↦ inferInstanceAs (Decidable (matA u v = true))
      refine permSimpleGraph_eq_of_adj_of_lt π fig9GraphA G
        (fig9Graph_props.2.2.2.2.1.trans hG_edges.symm) fun i j hij hadj ↦ ?_
      change matA i j = true at hadj
      simp only [π, permOfSurj7_apply]
      fin_cases i <;> fin_cases j <;> simp only [matA] at hadj <;> dsimp only at hij <;>
        first | exact absurd hij (by decide) | exact absurd hadj (by decide) |
          exact hva | exact hvb | exact hab_adj | exact hara | exact hbrb |
          exact (hfull_R x hxR (hnot_Sa x hxR (by simp [Sa, hSa, hxra]))
            (hnot_Sb x hxR (by simp [Sb, hSb, hxrb])) ra hraR hxra.symm).symm |
          exact (hfull_R y hyR (hnot_Sa y hyR (by simp [Sa, hSa, hyra]))
            (hnot_Sb y hyR (by simp [Sb, hSb, hyrb])) ra hraR hyra.symm).symm |
          exact (hfull_R x hxR (hnot_Sa x hxR (by simp [Sa, hSa, hxra]))
            (hnot_Sb x hxR (by simp [Sb, hSb, hxrb])) rb hrbR hxrb.symm).symm |
          exact (hfull_R y hyR (hnot_Sa y hyR (by simp [Sa, hSa, hyra]))
            (hnot_Sb y hyR (by simp [Sb, hSb, hyrb])) rb hrbR hyrb.symm).symm |
          exact hfull_R x hxR (hnot_Sa x hxR (by simp [Sa, hSa, hxra]))
            (hnot_Sb x hxR (by simp [Sb, hSb, hxrb])) y hyR hxy.symm
    exact toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, hiso⟩
  · have hba_adj : ¬ G.Adj b a := fun h ↦ hab_adj h.symm
    simp only [hab_adj, hba_adj, ↓reduceIte] at ha_nb_R hb_nb_R
    have hSa_c : Sa.card = 2 := ha_nb_R
    have hSb_c : Sb.card = 2 := hb_nb_R
    have hSaSb_le : (Sa ∩ Sb).card ≤ 2 := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Sa) (s₂ := Sb)); omega
    have hinter_cases : (Sa ∩ Sb).card = 2 ∨ (Sa ∩ Sb).card = 1 ∨ (Sa ∩ Sb).card = 0 := by omega
    rcases hinter_cases with h2 | h1 | h0
    · exfalso
      have hSa_eq_Sb : Sa = Sb :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
      rcases Finset.card_pos.mp (by omega : 0 < Sa.card) with ⟨r₁, hr₁_Sa⟩
      have hr₁R : r₁ ∈ R := (Finset.mem_inter.mp hr₁_Sa).2
      have har₁ : G.Adj a r₁ := (G.mem_neighborFinset a r₁).mp (Finset.mem_inter.mp hr₁_Sa).1
      have hbr₁ : G.Adj b r₁ :=
        (G.mem_neighborFinset b r₁).mp (Finset.mem_inter.mp (hSa_eq_Sb ▸ hr₁_Sa)).1
      have hsub4 : ({a, b} : Finset (Fin 7)) ∪ (R \ Sa) ⊆ G.neighborFinset r₁ := fun z hz ↦ by
        rw [G.mem_neighborFinset]
        rcases Finset.mem_union.mp hz with h1' | h2'
        · rcases Finset.mem_insert.mp h1' with hza | h1''
          · exact hza ▸ har₁.symm
          · rw [Finset.mem_singleton.mp h1'']; exact hbr₁.symm
        · have hzR : z ∈ R := (Finset.mem_sdiff.mp h2').1
          have hznSa : z ∉ Sa := (Finset.mem_sdiff.mp h2').2
          have hne : z ≠ r₁ := fun heq ↦ hznSa (heq ▸ hr₁_Sa)
          exact (hfull_R z hzR (hnot_Sa z hzR hznSa)
            (hnot_Sb z hzR (hSa_eq_Sb ▸ hznSa)) r₁ hr₁R hne.symm).symm
      have hdisj : Disjoint ({a, b} : Finset (Fin 7)) (R \ Sa) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzR := (Finset.mem_sdiff.mp hz2).1
        rcases Finset.mem_insert.mp hz1 with hza | hz1'
        · exact ((hmem_R z).mp hzR).2.1 hza
        · rw [Finset.mem_singleton.mp hz1'] at hzR; exact ((hmem_R b).mp hzR).2.2 rfl
      have hc := Finset.card_le_card hsub4
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab,
        Finset.card_sdiff_of_subset Finset.inter_subset_right, hR_card, hSa_c,
        SimpleGraph.card_neighborFinset_eq_degree, hoth r₁ ((hmem_R r₁).mp hr₁R).1] at hc
      omega
    · right; left
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
      have hu_mem : u ∈ Sa ∩ Sb := hu ▸ Finset.mem_singleton_self u
      have hu_Sa : u ∈ Sa := (Finset.mem_inter.mp hu_mem).1
      have hu_Sb : u ∈ Sb := (Finset.mem_inter.mp hu_mem).2
      have huR : u ∈ R := (Finset.mem_inter.mp hu_Sa).2
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_Sa, hSa_c]) with ⟨ra, hra_eq⟩
      rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu_Sb, hSb_c]) with ⟨rb, hrb_eq⟩
      have hra_mem : ra ∈ Sa.erase u := hra_eq ▸ Finset.mem_singleton_self ra
      have hrb_mem : rb ∈ Sb.erase u := hrb_eq ▸ Finset.mem_singleton_self rb
      have hra_u : ra ≠ u := Finset.ne_of_mem_erase hra_mem
      have hrb_u : rb ≠ u := Finset.ne_of_mem_erase hrb_mem
      have hra_Sa : ra ∈ Sa := Finset.mem_of_mem_erase hra_mem
      have hrb_Sb : rb ∈ Sb := Finset.mem_of_mem_erase hrb_mem
      have hraR : ra ∈ R := (Finset.mem_inter.mp hra_Sa).2
      have hrbR : rb ∈ R := (Finset.mem_inter.mp hrb_Sb).2
      have hrarb : ra ≠ rb := fun heq ↦ by
        have hm : ra ∈ Sa ∩ Sb := Finset.mem_inter.mpr ⟨hra_Sa, heq ▸ hrb_Sb⟩
        rw [hu, Finset.mem_singleton] at hm; exact hra_u hm
      have hra_nSb : ra ∉ Sb := fun h ↦ by
        have hm : ra ∈ Sa ∩ Sb := Finset.mem_inter.mpr ⟨hra_Sa, h⟩
        rw [hu, Finset.mem_singleton] at hm; exact hra_u hm
      have hSa_eq : Sa = {u, ra} := by rw [← Finset.insert_erase hu_Sa, hra_eq]
      have hSb_eq : Sb = {u, rb} := by rw [← Finset.insert_erase hu_Sb, hrb_eq]
      have hrem1 : (((R.erase u).erase ra).erase rb).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrarb.symm,
          Finset.mem_erase.mpr ⟨hrb_u, hrbR⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hra_u, hraR⟩),
          Finset.card_erase_of_mem huR, hR_card]
      rcases Finset.card_eq_one.mp hrem1 with ⟨w, hw_eq⟩
      have hw_mem : w ∈ ((R.erase u).erase ra).erase rb := hw_eq ▸ Finset.mem_singleton_self w
      have hw_rb : w ≠ rb := Finset.ne_of_mem_erase hw_mem
      have hw_ra : w ≠ ra := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
      have hw_u : w ≠ u :=
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem))
      have hwR : w ∈ R := Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem))
      have hau : G.Adj a u := (G.mem_neighborFinset a u).mp (Finset.mem_inter.mp hu_Sa).1
      have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp (Finset.mem_inter.mp hu_Sb).1
      have hara : G.Adj a ra := (G.mem_neighborFinset a ra).mp (Finset.mem_inter.mp hra_Sa).1
      have hbrb : G.Adj b rb := (G.mem_neighborFinset b rb).mp (Finset.mem_inter.mp hrb_Sb).1
      have hwna : ¬ G.Adj w a := hnot_Sa w hwR (by simp [Sa, hSa_eq, hw_u, hw_ra])
      have hwnb : ¬ G.Adj w b := hnot_Sb w hwR (by simp [Sb, hSb_eq, hw_u, hw_rb])
      have hwu : G.Adj w u := hfull_R w hwR hwna hwnb u huR hw_u.symm
      have hwra : G.Adj w ra := hfull_R w hwR hwna hwnb ra hraR hw_ra.symm
      have hwrb : G.Adj w rb := hfull_R w hwR hwna hwnb rb hrbR hw_rb.symm
      have hnb_u : G.neighborFinset u = {a, b, w} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
        · intro z hz; rw [G.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> [exact hau.symm; exact hbu.symm; exact hwu.symm]
        · have haw : a ≠ w := fun h ↦ ((hmem_R w).mp hwR).2.1 h.symm
          have hbw : b ≠ w := fun h ↦ ((hmem_R w).mp hwR).2.2 h.symm
          rw [SimpleGraph.card_neighborFinset_eq_degree, hoth u ((hmem_R u).mp huR).1,
            Finset.card_insert_of_notMem (by simp [hab, haw]), Finset.card_pair hbw]
      have hnu_ra : ¬ G.Adj u ra := fun hadj ↦ by
        have hm : ra ∈ G.neighborFinset u := (G.mem_neighborFinset u ra).mpr hadj
        rw [hnb_u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hra | hrb | hrw
        · exact ((hmem_R ra).mp hraR).2.1 hra
        · exact ((hmem_R ra).mp hraR).2.2 hrb
        · exact hw_ra hrw.symm
      have hrarb_adj : G.Adj ra rb := by
        have hdeg_ra := hR_nb_all ra hraR
        have hrab : ¬ G.Adj ra b := hnot_Sb ra hraR hra_nSb
        simp only [hara.symm, hrab, ↓reduceIte] at hdeg_ra
        have hsub : G.neighborFinset ra ∩ R ⊆ (R.erase ra).erase u := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hnu_ra (heq ▸ (G.mem_neighborFinset ra z).mp
            (Finset.mem_inter.mp hz).1).symm,
            Finset.mem_erase.mpr ⟨fun heq ↦ G.ne_of_adj ((G.mem_neighborFinset ra z).mp
              (Finset.mem_inter.mp hz).1) heq.symm, (Finset.mem_inter.mp hz).2⟩⟩
        have hce : ((R.erase ra).erase u).card ≤ (G.neighborFinset ra ∩ R).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hra_u.symm, huR⟩),
            Finset.card_erase_of_mem hraR, hR_card]; omega
        have heq := Finset.eq_of_subset_of_card_le hsub hce
        have hrb_mem' : rb ∈ G.neighborFinset ra ∩ R :=
          heq.symm ▸ Finset.mem_erase.mpr ⟨hrb_u, Finset.mem_erase.mpr ⟨hrarb.symm, hrbR⟩⟩
        exact (G.mem_neighborFinset ra rb).mp (Finset.mem_inter.mp hrb_mem').1
      have hReq : ({ra, rb, u, w} : Finset (Fin 7)) = R :=
        finset_eq_of_four_mem hR_card hraR hrbR huR hwR hrarb hra_u hw_ra.symm
          hrb_u hw_rb.symm hw_u.symm
      let π := permOfSurj7 ![v₀, a, b, ra, rb, u, w] (hsurj_of_R hReq)
      have hiso : permSimpleGraph π fig9GraphB = G := by
        let _ : DecidableRel fig9GraphB.Adj :=
          fun x y ↦ inferInstanceAs (Decidable (matB x y = true))
        refine permSimpleGraph_eq_of_adj_of_lt π fig9GraphB G
          (fig9Graph_props.2.2.2.2.2.1.trans hG_edges.symm) fun i j hij hadj ↦ ?_
        change matB i j = true at hadj
        simp only [π, permOfSurj7_apply]
        fin_cases i <;> fin_cases j <;> simp only [matB] at hadj <;> dsimp only at hij <;>
          first | exact absurd hij (by decide) | exact absurd hadj (by decide) |
            exact hva | exact hvb | exact hara | exact hau | exact hbrb | exact hbu |
            exact hrarb_adj | exact hwra.symm | exact hwrb.symm | exact hwu.symm
      exact toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, hiso⟩
    · right; right
      have hdisj : Disjoint Sa Sb :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      rcases Finset.card_eq_two.mp hSa_c with ⟨r₁, r₂, hr₁₂, hSa_eq⟩
      rcases Finset.card_eq_two.mp hSb_c with ⟨s₁, s₂, hs₁₂, hSb_eq⟩
      have hr₁_Sa : r₁ ∈ Sa := hSa_eq ▸ Finset.mem_insert_self r₁ {r₂}
      have hr₂_Sa : r₂ ∈ Sa := hSa_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      have hs₁_Sb : s₁ ∈ Sb := hSb_eq ▸ Finset.mem_insert_self s₁ {s₂}
      have hs₂_Sb : s₂ ∈ Sb := hSb_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
      have hr₁R : r₁ ∈ R := (Finset.mem_inter.mp hr₁_Sa).2
      have hr₂R : r₂ ∈ R := (Finset.mem_inter.mp hr₂_Sa).2
      have hs₁R : s₁ ∈ R := (Finset.mem_inter.mp hs₁_Sb).2
      have hs₂R : s₂ ∈ R := (Finset.mem_inter.mp hs₂_Sb).2
      have har₁ : G.Adj a r₁ := (G.mem_neighborFinset a r₁).mp (Finset.mem_inter.mp hr₁_Sa).1
      have har₂ : G.Adj a r₂ := (G.mem_neighborFinset a r₂).mp (Finset.mem_inter.mp hr₂_Sa).1
      have hbs₁ : G.Adj b s₁ := (G.mem_neighborFinset b s₁).mp (Finset.mem_inter.mp hs₁_Sb).1
      have hbs₂ : G.Adj b s₂ := (G.mem_neighborFinset b s₂).mp (Finset.mem_inter.mp hs₂_Sb).1
      have hr₁s₁ : r₁ ≠ s₁ := fun h ↦ Finset.disjoint_left.mp hdisj hr₁_Sa (h ▸ hs₁_Sb)
      have hr₁s₂ : r₁ ≠ s₂ := fun h ↦ Finset.disjoint_left.mp hdisj hr₁_Sa (h ▸ hs₂_Sb)
      have hr₂s₁ : r₂ ≠ s₁ := fun h ↦ Finset.disjoint_left.mp hdisj hr₂_Sa (h ▸ hs₁_Sb)
      have hr₂s₂ : r₂ ≠ s₂ := fun h ↦ Finset.disjoint_left.mp hdisj hr₂_Sa (h ▸ hs₂_Sb)
      have hr₁_nSb : r₁ ∉ Sb := Finset.disjoint_left.mp hdisj hr₁_Sa
      have hr₂_nSb : r₂ ∉ Sb := Finset.disjoint_left.mp hdisj hr₂_Sa
      have hReq : ({r₁, r₂, s₁, s₂} : Finset (Fin 7)) = R :=
        finset_eq_of_four_mem hR_card hr₁R hr₂R hs₁R hs₂R hr₁₂ hr₁s₁ hr₁s₂ hr₂s₁ hr₂s₂ hs₁₂
      by_cases hr₁₂_adj : G.Adj r₁ r₂
      · right
        have hD : ∀ u₁ u₂ : Fin 7, u₁ ≠ u₂ → ({u₁, u₂} : Finset (Fin 7)) = Sb →
            G.Adj r₁ u₂ → ¬ G.Adj r₁ u₁ →
            toUnlabeledSimpleGraph G = toUnlabeledSimpleGraph fig9GraphD :=
          fun u₁ u₂ hu₁₂ hSb' hr₁u₂ hr₁nu₁ ↦ by
            have hu₁_Sb : u₁ ∈ Sb := hSb' ▸ Finset.mem_insert_self u₁ {u₂}
            have hu₂_Sb : u₂ ∈ Sb := hSb' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
            have hu₁R : u₁ ∈ R := (Finset.mem_inter.mp hu₁_Sb).2
            have hu₂R : u₂ ∈ R := (Finset.mem_inter.mp hu₂_Sb).2
            have hbu₁ : G.Adj b u₁ := (G.mem_neighborFinset b u₁).mp (Finset.mem_inter.mp hu₁_Sb).1
            have hbu₂ : G.Adj b u₂ := (G.mem_neighborFinset b u₂).mp (Finset.mem_inter.mp hu₂_Sb).1
            have hr₁u₁' : r₁ ≠ u₁ := fun h ↦ hr₁_nSb (h ▸ hu₁_Sb)
            have hr₁u₂' : r₁ ≠ u₂ := fun h ↦ hr₁_nSb (h ▸ hu₂_Sb)
            have hr₂u₁' : r₂ ≠ u₁ := fun h ↦ hr₂_nSb (h ▸ hu₁_Sb)
            have hr₂u₂' : r₂ ≠ u₂ := fun h ↦ hr₂_nSb (h ▸ hu₂_Sb)
            have hu₁_nSa : u₁ ∉ Sa := Finset.disjoint_right.mp hdisj hu₁_Sb
            have hReq' : ({r₁, r₂, u₁, u₂} : Finset (Fin 7)) = R :=
              finset_eq_of_four_mem hR_card hr₁R hr₂R hu₁R hu₂R
                hr₁₂ hr₁u₁' hr₁u₂' hr₂u₁' hr₂u₂' hu₁₂
            have hdeg_u₁ := hR_nb_all u₁ hu₁R
            have hu₁a : ¬ G.Adj u₁ a := hnot_Sa u₁ hu₁R hu₁_nSa
            simp only [hu₁a, hbu₁.symm, ↓reduceIte] at hdeg_u₁
            have hsub : G.neighborFinset u₁ ∩ R ⊆ ({r₂, u₂} : Finset (Fin 7)) := fun z hz ↦ by
              have hzR := (Finset.mem_inter.mp hz).2
              rw [← hReq'] at hzR
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzR ⊢
              have hadj := (G.mem_neighborFinset u₁ z).mp (Finset.mem_inter.mp hz).1
              rcases hzR with rfl | rfl | rfl | rfl
              · exact (hr₁nu₁ hadj.symm).elim
              · exact Or.inl rfl
              · exact (G.ne_of_adj hadj rfl).elim
              · exact Or.inr rfl
            have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hr₂u₂']; omega)
            have hr₂u₁_adj : G.Adj r₂ u₁ := ((G.mem_neighborFinset u₁ r₂).mp
              (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self r₂ {u₂})).1).symm
            have hu₁u₂_adj : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp
              (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem
                (Finset.mem_singleton_self u₂))).1
            let π := permOfSurj7 ![v₀, a, b, r₁, r₂, u₁, u₂] (hsurj_of_R hReq')
            have hiso : permSimpleGraph π fig9GraphD = G := by
              let _ : DecidableRel fig9GraphD.Adj :=
                fun x y ↦ inferInstanceAs (Decidable (matD x y = true))
              refine permSimpleGraph_eq_of_adj_of_lt π fig9GraphD G
                (fig9Graph_props.2.2.2.2.2.2.2.1.trans hG_edges.symm) fun i j hij hadj ↦ ?_
              change matD i j = true at hadj
              simp only [π, permOfSurj7_apply]
              fin_cases i <;> fin_cases j <;> simp only [matD] at hadj <;> dsimp only at hij <;>
                first | exact absurd hij (by decide) | exact absurd hadj (by decide) |
                  exact hva | exact hvb | exact har₁ | exact har₂ | exact hbu₁ | exact hbu₂ |
                  exact hr₁₂_adj | exact hr₁u₂ | exact hr₂u₁_adj | exact hu₁u₂_adj
            exact toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, hiso⟩
        have hdeg_r₁ := hR_nb_all r₁ hr₁R
        simp only [har₁.symm, hnot_Sb r₁ hr₁R hr₁_nSb, ↓reduceIte] at hdeg_r₁
        have hr₂_nb : r₂ ∈ G.neighborFinset r₁ ∩ R :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₁ r₂).mpr hr₁₂_adj, hr₂R⟩
        have h1_r₁ : ((G.neighborFinset r₁ ∩ R).erase r₂).card = 1 := by
          rw [Finset.card_erase_of_mem hr₂_nb]; omega
        rcases Finset.card_eq_one.mp h1_r₁ with ⟨t, ht⟩
        have ht_mem : t ∈ (G.neighborFinset r₁ ∩ R).erase r₂ := ht ▸ Finset.mem_singleton_self t
        have ht_ne : t ≠ r₂ := Finset.ne_of_mem_erase ht_mem
        have ht_nb : t ∈ G.neighborFinset r₁ ∩ R := Finset.mem_of_mem_erase ht_mem
        have htR : t ∈ R := (Finset.mem_inter.mp ht_nb).2
        have hr₁t : G.Adj r₁ t := (G.mem_neighborFinset r₁ t).mp (Finset.mem_inter.mp ht_nb).1
        have ht_Sb : t = s₁ ∨ t = s₂ := by
          rw [← hReq] at htR
          simp only [Finset.mem_insert, Finset.mem_singleton] at htR
          rcases htR with htr₁ | htr₂ | hts₁ | hts₂
          · exact (G.ne_of_adj hr₁t htr₁.symm).elim
          · exact (ht_ne htr₂).elim
          · exact Or.inl hts₁
          · exact Or.inr hts₂
        have hnot_other : ∀ z ∈ R, z ≠ r₂ → z ≠ t → ¬ G.Adj r₁ z := fun z hz hzr₂ hzt hadj ↦ by
          have hm : z ∈ (G.neighborFinset r₁ ∩ R).erase r₂ := Finset.mem_erase.mpr
            ⟨hzr₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r₁ z).mpr hadj, hz⟩⟩
          rw [ht, Finset.mem_singleton] at hm; exact hzt hm
        rcases ht_Sb with hts₁ | hts₂
        · exact hD s₂ s₁ hs₁₂.symm (by rw [Finset.pair_comm]; exact hSb_eq.symm) (hts₁ ▸ hr₁t)
            (hnot_other s₂ hs₂R hr₂s₂.symm (hts₁ ▸ hs₁₂.symm))
        · exact hD s₁ s₂ hs₁₂ hSb_eq.symm (hts₂ ▸ hr₁t)
            (hnot_other s₁ hs₁R hr₂s₁.symm (hts₂ ▸ hs₁₂))
      · left
        have hnb_pairs : ∀ r ∈ Sa, ¬ G.Adj r r₁ → ¬ G.Adj r r₂ →
            G.Adj r s₁ ∧ G.Adj r s₂ := fun r hr hnr₁ hnr₂ ↦ by
          have hrR : r ∈ R := (Finset.mem_inter.mp hr).2
          have hra : G.Adj r a := ((G.mem_neighborFinset a r).mp (Finset.mem_inter.mp hr).1).symm
          have hrb : ¬ G.Adj r b := hnot_Sb r hrR (Finset.disjoint_left.mp hdisj hr)
          have hdeg := hR_nb_all r hrR
          simp only [hra, hrb, ↓reduceIte] at hdeg
          have hsub : G.neighborFinset r ∩ R ⊆ ({s₁, s₂} : Finset (Fin 7)) := fun z hz ↦ by
            have hzR := (Finset.mem_inter.mp hz).2
            rw [← hReq] at hzR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzR ⊢
            have hadj := (G.mem_neighborFinset r z).mp (Finset.mem_inter.mp hz).1
            rcases hzR with rfl | rfl | rfl | rfl
            · exact (hnr₁ hadj).elim
            · exact (hnr₂ hadj).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hs₁₂]; omega)
          exact ⟨(G.mem_neighborFinset r s₁).mp
              (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self s₁ {s₂})).1,
            (G.mem_neighborFinset r s₂).mp
              (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem
                (Finset.mem_singleton_self s₂))).1⟩
        have h1s := hnb_pairs r₁ hr₁_Sa (fun h ↦ G.ne_of_adj h rfl) hr₁₂_adj
        have h2s := hnb_pairs r₂ hr₂_Sa (fun h ↦ hr₁₂_adj h.symm) (fun h ↦ G.ne_of_adj h rfl)
        let π := permOfSurj7 ![v₀, a, b, r₁, r₂, s₁, s₂] (hsurj_of_R hReq)
        have hiso : permSimpleGraph π fig9GraphC = G := by
          let _ : DecidableRel fig9GraphC.Adj :=
            fun x y ↦ inferInstanceAs (Decidable (matC x y = true))
          refine permSimpleGraph_eq_of_adj_of_lt π fig9GraphC G
            (fig9Graph_props.2.2.2.2.2.2.1.trans hG_edges.symm) fun i j hij hadj ↦ ?_
          change matC i j = true at hadj
          simp only [π, permOfSurj7_apply]
          fin_cases i <;> fin_cases j <;> simp only [matC] at hadj <;> dsimp only at hij <;>
            first | exact absurd hij (by decide) | exact absurd hadj (by decide) |
              exact hva | exact hvb | exact har₁ | exact har₂ | exact hbs₁ | exact hbs₂ |
              exact h1s.1 | exact h1s.2 | exact h2s.1 | exact h2s.2
        exact toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, hiso⟩

/-- Exact unlabeled ground-state degeneracy `8` at `N = 7`, `E₀ = 1`, `E₁ = 1`, `0 < J`
(Section 4.2, Fig. 9). -/
theorem card_unlabeled_groundStates_fig9_one {J : ℝ} (hJ : 0 < J) :
    (Finset.univ.filter (fun G_u : UnlabeledSimpleGraph 7 ↦
      isingGraphEnergy J 1 1 G_u.out = 43 * J)).card = 8 := by
  classical
  let gA := toUnlabeledSimpleGraph fig9GraphA
  let gB := toUnlabeledSimpleGraph fig9GraphB
  let gC := toUnlabeledSimpleGraph fig9GraphC
  let gD := toUnlabeledSimpleGraph fig9GraphD
  let gAc := toUnlabeledSimpleGraph fig9GraphAᶜ
  let gBc := toUnlabeledSimpleGraph fig9GraphBᶜ
  let gCc := toUnlabeledSimpleGraph fig9GraphCᶜ
  let gDc := toUnlabeledSimpleGraph fig9GraphDᶜ
  let target : Finset (UnlabeledSimpleGraph 7) := {gA, gB, gC, gD, gAc, gBc, gCc, gDc}
  have hising_compl : ∀ H : SimpleGraph (Fin 7),
      isingGraphEnergy J 1 1 Hᶜ = isingGraphEnergy J 1 1 H := fun H ↦ by
    simp [isingGraphEnergy_def, add_comm]
  have hmem_degTwo : ∀ H : SimpleGraph (Fin 7),
      (H.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → H.degree v = 3) →
      isingGraphEnergy J 1 1 (toUnlabeledSimpleGraph H).out = 43 * J := fun H hdeg ↦ by
    rcases toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out (toUnlabeledSimpleGraph H))
      with ⟨π, hπ⟩
    rw [← hπ, isingGraphEnergy_permSimpleGraph]
    exact (fig9_seven_antiferro_one_eq_iff hJ H).mpr ⟨0, Or.inl hdeg.1, hdeg.2⟩
  have hmem_compl : ∀ H : SimpleGraph (Fin 7),
      (H.degree 0 = 2 ∧ ∀ v : Fin 7, v ≠ 0 → H.degree v = 3) →
      isingGraphEnergy J 1 1 (toUnlabeledSimpleGraph Hᶜ).out = 43 * J := fun H hdeg ↦ by
    rcases toUnlabeledSimpleGraph_eq_iff.mp (toUnlabeledSimpleGraph_out (toUnlabeledSimpleGraph Hᶜ))
      with ⟨π, hπ⟩
    rw [← hπ, isingGraphEnergy_permSimpleGraph, hising_compl]
    exact (fig9_seven_antiferro_one_eq_iff hJ H).mpr ⟨0, Or.inl hdeg.1, hdeg.2⟩
  have hfilter_eq : Finset.univ.filter (fun G_u : UnlabeledSimpleGraph 7 ↦
      isingGraphEnergy J 1 1 G_u.out = 43 * J) = target := by
    ext G_u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, target]
    constructor
    · intro heq
      rcases (fig9_seven_antiferro_one_eq_iff hJ G_u.out).mp heq with ⟨v₀, hv₀, hoth⟩
      rcases hv₀ with h2 | h4
      · have hclass := exists_perm_fig9_degTwo G_u.out h2 hoth
        rw [toUnlabeledSimpleGraph_out] at hclass
        rcases hclass with hA | hB | hC | hD
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
        · exact Or.inr (Or.inr (Or.inl hC))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hD)))
      · have hc2 : G_u.outᶜ.degree v₀ = 2 := by
          have hle : G_u.out.degree v₀ ≤ 6 := by
            have hlt := G_u.out.degree_lt_card_verts v₀; rw [Fintype.card_fin] at hlt; omega
          rw [SimpleGraph.degree_compl, Fintype.card_fin]; omega
        have hc_oth : ∀ v : Fin 7, v ≠ v₀ → G_u.outᶜ.degree v = 3 := fun v hv ↦ by
          have hle : G_u.out.degree v ≤ 6 := by
            have hlt := G_u.out.degree_lt_card_verts v; rw [Fintype.card_fin] at hlt; omega
          rw [SimpleGraph.degree_compl, Fintype.card_fin, hoth v hv]
        have hclass := exists_perm_fig9_degTwo G_u.outᶜ hc2 hc_oth
        have hlift : ∀ H : SimpleGraph (Fin 7),
            toUnlabeledSimpleGraph G_u.outᶜ = toUnlabeledSimpleGraph H →
            G_u = toUnlabeledSimpleGraph Hᶜ := fun H heqH ↦ by
          rcases toUnlabeledSimpleGraph_eq_iff.mp heqH with ⟨π, hπ⟩
          have h1 := congrArg compl hπ
          rw [← permSimpleGraph_compl, compl_compl] at h1
          rw [← toUnlabeledSimpleGraph_out G_u]
          exact toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, h1⟩
        rcases hclass with hA | hB | hC | hD
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlift fig9GraphA hA)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlift fig9GraphB hB))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlift fig9GraphC hC)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hlift fig9GraphD hD)))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hmem_degTwo fig9GraphA fig9Graph_props.1
      · exact hmem_degTwo fig9GraphB fig9Graph_props.2.1
      · exact hmem_degTwo fig9GraphC fig9Graph_props.2.2.1
      · exact hmem_degTwo fig9GraphD fig9Graph_props.2.2.2.1
      · exact hmem_compl fig9GraphA fig9Graph_props.1
      · exact hmem_compl fig9GraphB fig9Graph_props.2.1
      · exact hmem_compl fig9GraphC fig9Graph_props.2.2.1
      · exact hmem_compl fig9GraphD fig9Graph_props.2.2.2.1
  have hsep_tri : ∀ H₁ H₂ : SimpleGraph (Fin 7), triCount H₁ ≠ triCount H₂ →
      toUnlabeledSimpleGraph H₁ ≠ toUnlabeledSimpleGraph H₂ := fun H₁ H₂ hne heq ↦ by
    rcases toUnlabeledSimpleGraph_eq_iff.mp heq with ⟨π, hπ⟩
    exact hne (by rw [← hπ, triCount_permSimpleGraph])
  have hsep_compl : ∀ H₁ H₂ : SimpleGraph (Fin 7),
      toUnlabeledSimpleGraph H₁ ≠ toUnlabeledSimpleGraph H₂ →
      toUnlabeledSimpleGraph H₁ᶜ ≠ toUnlabeledSimpleGraph H₂ᶜ := fun H₁ H₂ hne heq ↦ by
    rcases toUnlabeledSimpleGraph_eq_iff.mp heq with ⟨π, hπ⟩
    rw [permSimpleGraph_compl] at hπ
    exact hne (toUnlabeledSimpleGraph_eq_iff.mpr ⟨π, by simpa using congrArg compl hπ⟩)
  have hsep_edge : ∀ H₁ H₂ : SimpleGraph (Fin 7),
      Nat.card H₁.edgeSet = 10 → Nat.card H₂.edgeSet = 10 →
      toUnlabeledSimpleGraph H₁ ≠ toUnlabeledSimpleGraph H₂ᶜ := fun H₁ H₂ h1 h2 heq ↦ by
    rcases toUnlabeledSimpleGraph_eq_iff.mp heq with ⟨π, hπ⟩
    have hc1 := congrArg (fun X : SimpleGraph (Fin 7) ↦ Nat.card X.edgeSet) hπ
    rw [natCard_edgeSet_permSimpleGraph7, h1] at hc1
    have hsum := natCard_edgeSet_add_compl H₂
    have h7 : (7 : ℕ).choose 2 = 21 := by decide
    omega
  have hp := fig9Graph_props
  have hAB : gA ≠ gB := hsep_tri _ _ (by omega)
  have hAC : gA ≠ gC := hsep_tri _ _ (by omega)
  have hAD : gA ≠ gD := hsep_tri _ _ (by omega)
  have hBC : gB ≠ gC := hsep_tri _ _ (by omega)
  have hBD : gB ≠ gD := hsep_tri _ _ (by omega)
  have hCD : gC ≠ gD := hsep_tri _ _ (by omega)
  have hABc : gAc ≠ gBc := hsep_compl _ _ hAB
  have hACc : gAc ≠ gCc := hsep_compl _ _ hAC
  have hADc : gAc ≠ gDc := hsep_compl _ _ hAD
  have hBCc : gBc ≠ gCc := hsep_compl _ _ hBC
  have hBDc : gBc ≠ gDc := hsep_compl _ _ hBD
  have hCDc : gCc ≠ gDc := hsep_compl _ _ hCD
  have heA : Nat.card fig9GraphA.edgeSet = 10 := hp.2.2.2.2.1
  have heB : Nat.card fig9GraphB.edgeSet = 10 := hp.2.2.2.2.2.1
  have heC : Nat.card fig9GraphC.edgeSet = 10 := hp.2.2.2.2.2.2.1
  have heD : Nat.card fig9GraphD.edgeSet = 10 := hp.2.2.2.2.2.2.2.1
  rw [hfilter_eq]
  dsimp only [target]
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hAB, hAC, hAD, hsep_edge fig9GraphA fig9GraphA heA heA,
        hsep_edge fig9GraphA fig9GraphB heA heB, hsep_edge fig9GraphA fig9GraphC heA heC,
        hsep_edge fig9GraphA fig9GraphD heA heD⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hBC, hBD, hsep_edge fig9GraphB fig9GraphA heB heA,
        hsep_edge fig9GraphB fig9GraphB heB heB, hsep_edge fig9GraphB fig9GraphC heB heC,
        hsep_edge fig9GraphB fig9GraphD heB heD⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hCD, hsep_edge fig9GraphC fig9GraphA heC heA,
        hsep_edge fig9GraphC fig9GraphB heC heB, hsep_edge fig9GraphC fig9GraphC heC heC,
        hsep_edge fig9GraphC fig9GraphD heC heD⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsep_edge fig9GraphD fig9GraphA heD heA,
        hsep_edge fig9GraphD fig9GraphB heD heB, hsep_edge fig9GraphD fig9GraphC heD heC,
        hsep_edge fig9GraphD fig9GraphD heD heD⟩),
    Finset.card_insert_of_notMem (by simp [hABc, hACc, hADc]),
    Finset.card_insert_of_notMem (by simp [hBCc, hBDc]),
    Finset.card_pair hCDc]

/-- Fig. 9 (`N = 7`, `E₁ = 1`) ground-state summary across `E₀ < 0`, `E₀ = 0`, `E₀ = 1 / 2`, and
`E₀ = 1`, including the `4` angle-free ground states at `E₀ = 0`, the two non-isomorphic `2`-regular
complement witnesses (`C_7` and `C_3 ⊔ C_4`) at `E₀ = 1 / 2`, and the exact `8` unlabeled ground
states of degree sequence `(3^6, 2)` or `(3^6, 4)` at `E₀ = 1`. -/
theorem fig9_seven_ground_states_summary :
    (∀ {J E₀ : ℝ}, 0 < J → E₀ < 0 → E₀ < 1 → ∀ G : SimpleGraph (Fin 7),
      isingGraphEnergy J E₀ 1 G = J * E₀ * 7 * 15 ↔ G = ⊤) ∧
    ((Finset.univ.filter (fun G_u : UnlabeledSimpleGraph 7 ↦
      isingGraphEnergy 1 0 1 G_u.out = 0)).card = 4) ∧
    (∀ {J : ℝ}, 0 < J → ∀ G : SimpleGraph (Fin 7),
      28 * J ≤ isingGraphEnergy J (1 / 2) 1 G ∧
        (let _ := Classical.decRel G.Adj
        isingGraphEnergy J (1 / 2) 1 G = 28 * J ↔ Gᶜ.IsRegularOfDegree 2)) ∧
    (∃ G₁ G₂ : SimpleGraph (Fin 7),
      toUnlabeledSimpleGraph G₁ ≠ toUnlabeledSimpleGraph G₂ ∧
      (∀ [∀ v, Fintype (G₁ᶜ.neighborSet v)], G₁ᶜ.IsRegularOfDegree 2) ∧
      (∀ [∀ v, Fintype (G₂ᶜ.neighborSet v)], G₂ᶜ.IsRegularOfDegree 2) ∧
      ∀ {J : ℝ}, 0 < J →
        isingGraphEnergy J (1 / 2) 1 G₁ = 28 * J ∧
        isingGraphEnergy J (1 / 2) 1 G₂ = 28 * J) ∧
    (∀ {J : ℝ}, 0 < J →
      (∀ G : SimpleGraph (Fin 7), 43 * J ≤ isingGraphEnergy J 1 1 G ∧
        (let _ := Classical.decRel G.Adj
        isingGraphEnergy J 1 1 G = 43 * J ↔
          ∃ v₀ : Fin 7, (G.degree v₀ = 2 ∨ G.degree v₀ = 4) ∧ ∀ v ≠ v₀, G.degree v = 3)) ∧
      (Finset.univ.filter (fun G_u : UnlabeledSimpleGraph 7 ↦
        isingGraphEnergy J 1 1 G_u.out = 43 * J)).card = 8) := by
  classical
  have h7 : ∀ [∀ v, Fintype (cycleSevenᶜᶜ.neighborSet v)],
      cycleSevenᶜᶜ.IsRegularOfDegree 2 := fun {_} ↦
    isRegularOfDegree_compl_compl_of_card cycleSeven
      (fun v w ↦ (v.1 + 1) % 7 = w.1 ∨ (w.1 + 1) % 7 = v.1)
      (fun _ _ ↦ Iff.rfl) card_filter_cycleSeven
  have h34 : ∀ [∀ v, Fintype (cycleThreeUnionFourᶜᶜ.neighborSet v)],
      cycleThreeUnionFourᶜᶜ.IsRegularOfDegree 2 := fun {_} ↦
    isRegularOfDegree_compl_compl_of_card cycleThreeUnionFour
      (fun v w ↦ (v.1 < 3 ∧ w.1 < 3 ∧ v ≠ w) ∨
        (3 ≤ v.1 ∧ 3 ≤ w.1 ∧ ((v.1 - 3 + 1) % 4 = w.1 - 3 ∨ (w.1 - 3 + 1) % 4 = v.1 - 3)))
      (fun _ _ ↦ Iff.rfl) card_filter_cycleThreeUnionFour
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J E₀ hJ hE₀ hE₀₁ G
    simpa [Nat.choose] using
      isingGraphEnergy_ferro_eq_min_iff_eq_top (N := 7) (by decide) hJ hE₀ hE₀₁ G
  · simpa using card_unlabeled_groundStates_zero_regime (N := 7) one_pos one_pos
  · intro J hJ G
    exact ⟨fig9_seven_antiferro_half_ge hJ.le G, fig9_seven_antiferro_half_eq_iff hJ G⟩
  · refine ⟨cycleSevenᶜ, cycleThreeUnionFourᶜ,
      cycleSeven_compl_not_iso_cycleThreeUnionFour_compl,
      h7, h34, fun {J} hJ ↦ ⟨?_, ?_⟩⟩
    · exact (fig9_seven_antiferro_half_eq_iff hJ cycleSevenᶜ).mpr h7
    · exact (fig9_seven_antiferro_half_eq_iff hJ cycleThreeUnionFourᶜ).mpr h34
  · intro J hJ
    exact ⟨fun G ↦ ⟨fig9_seven_antiferro_one_ge hJ.le G, fig9_seven_antiferro_one_eq_iff hJ G⟩,
      card_unlabeled_groundStates_fig9_one hJ⟩

end Papers.arxiv_2509_08296
