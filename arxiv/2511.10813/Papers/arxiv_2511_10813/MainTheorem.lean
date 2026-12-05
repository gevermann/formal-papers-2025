module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.CaseE1
public import Papers.arxiv_2511_10813.CaseV
public import Papers.arxiv_2511_10813.CaseVI
public import Papers.arxiv_2511_10813.LowerTriangular

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Classification Theorem for $4 \times 2$ Standardized Abelian Cayley Graphs

Assembles all cases of Theorem 1.2 for `arXiv:2511.10813` (*Four plane unit
vectors generate a $3$-colorable graph*) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `thm_main_colorable_or_triTriangle`: any loopless $4 \times 2$ integer matrix with no zero rows
  either generates a $3$-colorable SACG or satisfies `IsTriTriangleFour`.
* `thm_main`: Theorem 1.2 classifying the chromatic number of any nonbipartite, loopless
  $4 \times 2$ SACG with no zero rows as $4$ (iff `IsTriTriangleFour M`) or $3$ (otherwise).

## Source correspondence

* Section 1, Theorem 1.2 (`\label{thm:main}`, lines 200–206) and Sections 5–6 (lines 517–797):
  `thm_main_colorable_or_triTriangle`, `thm_main`.

## Formalization Notes

None (rank $< 2$ and bipartite cases are handled uniformly without relying on Proposition 4.11
in rank $1$, and exceptional cases `(iii)-(iv)` use the corrected signs from `ModifiedHNF.lean`).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Elementary Rank, Preservation, and Transformation Helpers -/

private theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem swap13_4_eval : Equiv.swap (1 : Fin 4) 3 0 = 0 ∧
    Equiv.swap (1 : Fin 4) 3 1 = 3 ∧ Equiv.swap (1 : Fin 4) 3 2 = 2 ∧
    Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide

private theorem lift_color3_or_tri_left {M : Matrix (Fin 4) (Fin 2) ℤ}
    {P : Matrix (Fin 4) (Fin 4) ℤ} (hP : IsSignedPermMatrix P) :
    (sacgGraph (P * M)).Colorable 3 ∨ IsTriTriangleFour (P * M) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_signedPerm_mul_iff M hP 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P' * P, U', a, b, c, hP'.mul hP, hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem lift_color3_or_tri_right {M : Matrix (Fin 4) (Fin 2) ℤ}
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U) :
    (sacgGraph (M * U)).Colorable 3 ∨ IsTriTriangleFour (M * U) →
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M :=
  fun h ↦ h.imp (fun hc ↦ (colorable_mul_unimodular_iff M hU 3).mp hc) fun htri ↦ by
    obtain ⟨P', U', a, b, c, hP', hU', hd, hm⟩ := (isTriTriangleFour_iff _).mp htri
    rw [isTriTriangleFour_iff]
    exact ⟨P', U * U', a, b, c, hP', hU.mul hU', hd, by simpa [Matrix.mul_assoc] using hm⟩

private theorem hasNoZeroRows_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasNoZeroRows (M * U) ↔ HasNoZeroRows M := by
  have hfwd : ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : Matrix (Fin r) (Fin r) ℤ),
      HasNoZeroRows (A * B) → HasNoZeroRows A := fun A B hAB i ↦ by
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff _).mp hAB i
    by_contra! hA
    apply hj
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul]
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  exact ⟨hfwd M U, fun hM ↦ hfwd (M * U) V (by rwa [Matrix.mul_assoc, hUV, Matrix.mul_one])⟩

private theorem rank_mul_unimodular {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    Matrix.rank ((M * U).map (Int.castRingHom ℚ)) = Matrix.rank (M.map (Int.castRingHom ℚ)) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  refine le_antisymm (by rw [Matrix.map_mul]; exact Matrix.rank_mul_le_left _ _) ?_
  nth_rw 1 [← Matrix.mul_one M, ← hUV, ← Matrix.mul_assoc, Matrix.map_mul]
  exact Matrix.rank_mul_le_left _ _

private theorem det_zero_of_rank_lt_two {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) < 2) (i k : Fin m) :
    M i 0 * M k 1 - M i 1 * M k 0 = 0 := by
  by_contra hne
  let MQ := M.map (Int.castRingHom ℚ)
  have hneQ : (M i 0 : ℚ) * (M k 1 : ℚ) - (M i 1 : ℚ) * (M k 0 : ℚ) ≠ 0 := by exact_mod_cast hne
  have hli : LinearIndependent ℚ (Matrix.col MQ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hi := congrFun hc i
    have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Fin.sum_univ_two,
      MQ, Matrix.map_apply, eq_intCast, Pi.zero_apply] at hi hk
    have hc0 : c 0 = 0 := mul_left_cancel₀ hneQ <| by linear_combination M k 1 * hi - M i 1 * hk
    have hc1 : c 1 = 0 := mul_left_cancel₀ hneQ <| by linear_combination M i 0 * hk - M k 0 * hi
    fin_cases j <;> assumption
  have hrk : Matrix.rank MQ = 2 := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  change Matrix.rank MQ < 2 at hrank
  omega

private theorem not_row_three_dvd_mul_unimodular {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (M * U) i 0 ∧ (3 : ℤ) ∣ (M * U) i 1) := by
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  intro i ⟨h0, h1⟩
  apply h i
  have hM : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  constructor <;> (conv_rhs => rw [hM, Matrix.mul_apply, Fin.sum_univ_two]) <;>
    exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

private theorem not_row_three_dvd_signedPerm_mul {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (h : ∀ i : Fin m, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1)) :
    ∀ i : Fin m, ¬ ((3 : ℤ) ∣ (P * M) i 0 ∧ (3 : ℤ) ∣ (P * M) i 1) := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, ε, hε, rfl⟩
  intro i ⟨h0, h1⟩
  apply h (σ i)
  have hrow (j : Fin 2)
      (hj : (3 : ℤ) ∣ (Matrix.of (fun r c ↦ if c = σ r then ε r else 0) * M) i j) :
      (3 : ℤ) ∣ M (σ i) j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hj
    rcases hε i with hs | hs <;> simpa [hs] using hj
  exact ⟨hrow 0 h0, hrow 1 h1⟩

private theorem no_pair_three_dvd_mul_unimodular {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U)
    (hnopair : ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ (M * U) i 0 + ε * (M * U) j 0 ∧
      (3 : ℤ) ∣ (M * U) i 1 + ε * (M * U) j 1 := by
  rintro ⟨i, j, ε, hij, hε, h0, h1⟩
  apply hnopair
  obtain ⟨V, hUV, _⟩ := hU.exists_inv
  have hM : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  refine ⟨i, j, ε, hij, hε, ?_, ?_⟩ <;>
    (conv_rhs => rw [hM, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]) <;>
    · rw [show ∀ a b c d e f : ℤ,
          (a * b + c * d) + ε * (e * b + f * d) = (a + ε * e) * b + (c + ε * f) * d by
        intro a b c d e f; ring]
      exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

private theorem no_pair_three_dvd_signedPerm_mul {m : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ)
    {P : Matrix (Fin m) (Fin m) ℤ} (hP : IsSignedPermMatrix P)
    (hnopair : ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1) :
    ¬ ∃ (i j : Fin m) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ) ∣ (P * M) i 0 + ε * (P * M) j 0 ∧
      (3 : ℤ) ∣ (P * M) i 1 + ε * (P * M) j 1 := by
  rcases (isSignedPermMatrix_iff P).mp hP with ⟨σ, εp, hεp, rfl⟩
  rintro ⟨i, j, ε, hij, hε, h0, h1⟩
  apply hnopair
  have hpm (r : Fin m) (c : Fin 2) :
      (Matrix.of (fun a b ↦ if b = σ a then εp a else 0) * M) r c = εp r * M (σ r) c := by
    simp [Matrix.mul_apply]
  rw [hpm i 0, hpm j 0] at h0
  rw [hpm i 1, hpm j 1] at h1
  refine ⟨σ i, σ j, εp i * ε * εp j, fun h ↦ hij (σ.injective h), ?_, ?_, ?_⟩
  · rcases hεp i with h1' | h1' <;> rcases hεp j with h2' | h2' <;> rcases hε with h3' | h3' <;>
      simp [h1', h2', h3']
  · have hmul : M (σ i) 0 + εp i * ε * εp j * M (σ j) 0 =
        εp i * (εp i * M (σ i) 0 + ε * (εp j * M (σ j) 0)) := by
      rcases hεp i with h1' | h1' <;> simp [h1'] <;> ring
    rw [hmul]
    exact dvd_mul_of_dvd_right h0 _
  · have hmul : M (σ i) 1 + εp i * ε * εp j * M (σ j) 1 =
        εp i * (εp i * M (σ i) 1 + ε * (εp j * M (σ j) 1)) := by
      rcases hεp i with h1' | h1' <;> simp [h1'] <;> ring
    rw [hmul]
    exact dvd_mul_of_dvd_right h1 _

private theorem case_rank_lt_two (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M)
    (hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) < 2) :
    (sacgGraph M).Colorable 3 := by
  obtain ⟨U, hU, hgcd, hzero⟩ := exists_unimodular_row_gcd M
  let M₁ := M * U
  have hgcd_pos : 0 < M₁ 0 0 := by
    rw [show M₁ 0 0 = (Int.gcd (M 0 0) (M 0 1) : ℤ) from hgcd]
    obtain ⟨j, hj⟩ := (hasNoZeroRows_iff M).mp hrows 0
    rcases fin2_cases j with rfl | rfl
    · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hj)
    · exact Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right _ hj)
  have hrank₁ : Matrix.rank (M₁.map (Int.castRingHom ℚ)) < 2 := by
    rw [rank_mul_unimodular M hU]; exact hrank
  have hcol1 : ∀ i : Fin 4, M₁ i 1 = 0 := fun i ↦ by
    have hdet := det_zero_of_rank_lt_two M₁ hrank₁ 0 i
    change M₁ 0 0 * M₁ i 1 - M₁ 0 1 * M₁ i 0 = 0 at hdet
    rw [show M₁ 0 1 = 0 from hzero, zero_mul, sub_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (ne_of_gt hgcd_pos)
  let M₂ : Matrix (Fin 4) (Fin 1) ℤ :=
    Matrix.of fun i j ↦ M₁ i ((1 : Fin 2).succAbove j)
  have hnoloop₁ : ¬ HasLoops M₁ := by
    simpa [M₁, hasLoops_mul_unimodular M hU] using hnoloop
  have hnoloop₂ : ¬ HasLoops M₂ := by
    rwa [hasLoops_congr_heubergerSubgroup (heubergerSubgroup_deleteZeroCol M₁ 1 hcol1)]
  have hcol₂ : (sacgGraph M₂).Colorable 3 :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
      rcases Int.even_or_odd (∑ i : Fin 4, M₂ i 0) with hev | hod
      · rw [tomato_cage_even (by decide) M₂ hnoloop₂ hev]; norm_num
      · rw [tomato_cage_odd M₂ hnoloop₂ hod]; norm_num
  have hcol₁ : (sacgGraph M₁).Colorable 3 :=
    hcol₂.of_hom (sacgGraph_deleteZeroCol_iso M₁ 1 hcol1).symm.toHom
  exact (colorable_mul_unimodular_iff M hU 3).mp hcol₁

private theorem mhnf_loops_firstCol_e1 (M : Matrix (Fin 3) (Fin 2) ℤ) (hM : IsModifiedHNF M)
    (hloop : HasLoops M) (h0_ndvd : ¬ (3 : ℤ) ∣ M 0 0) :
    (fun i ↦ M i 0) = Pi.single 0 1 := by
  rcases (hasLoops_iff_of_isModifiedHNF M hM).mp hloop with h | h
  · exact h
  · exfalso
    have hmod : M 1 1 ≡ M 2 1 [ZMOD 3] := hM.modThree_cond.resolve_left h0_ndvd
    have h11 : M 1 1 = 0 := by simpa using congrFun h 1
    have h21 : M 2 1 = 1 := by simpa using congrFun h 2
    rw [h11, h21] at hmod
    exact absurd hmod (by decide)

/-! ### Main Theorem (`Theorem 1.2`) -/

/-- Disjunction form of Theorem 1.2: every loopless $4 \times 2$ integer matrix with no zero rows
either generates a $3$-colorable SACG or satisfies `IsTriTriangleFour`. -/
theorem thm_main_colorable_or_triTriangle (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hrows : HasNoZeroRows M) (hnoloop : ¬ HasLoops M) :
    (sacgGraph M).Colorable 3 ∨ IsTriTriangleFour M := by
  by_cases hrank : Matrix.rank (M.map (Int.castRingHom ℚ)) = 2
  · by_cases hdiv : ∃ i : Fin 4, (3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1
    · exact Or.inl (four_by_two_three_divisible_row_lemma M hrows hnoloop hdiv)
    · push Not at hdiv
      by_cases hpair : ∃ (i j : Fin 4) (ε : ℤ), i ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
          (3 : ℤ) ∣ M i 0 + ε * M j 0 ∧ (3 : ℤ) ∣ M i 1 + ε * M j 1
      · exact thm_main_case1_pair M hrows hnoloop hpair
      · have hnodiv : ∀ i : Fin 4, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1) :=
          fun i ⟨h0, h1⟩ ↦ hdiv i h0 h1
        obtain ⟨P, U, hP, hU, hpre⟩ := exists_preModifiedHNF M hrows hrank
        let M' := P * M * U
        have hrows' : HasNoZeroRows M' :=
          (hasNoZeroRows_mul_unimodular _ hU).mpr ((hasNoZeroRows_signedPerm_mul M hP).mpr hrows)
        have hnodiv' := not_row_three_dvd_mul_unimodular _ hU
          (not_row_three_dvd_signedPerm_mul M hP hnodiv)
        have hnopair' := no_pair_three_dvd_mul_unimodular _ hU
          (no_pair_three_dvd_signedPerm_mul M hP hpair)
        refine lift_color3_or_tri_left hP (lift_color3_or_tri_right hU ?_)
        rw [isPreModifiedHNF_iff] at hpre
        rcases hpre with ⟨_, h30, h31⟩ | h23 | h34
        · exact absurd ⟨0, 1, 1, by decide, Or.inl rfl,
            by simpa using h30, by simpa using h31⟩ hnopair'
        · rcases h23 with hzero | hZ
          · exfalso
            apply hzero
            rw [hasNoZeroRows_iff]
            intro i
            rcases fin3_cases i with rfl | rfl | rfl
            · simpa using (hasNoZeroRows_iff M').mp hrows' 0
            · by_contra! hz
              have hz0 : M' 1 0 + M' 2 0 = 0 := by simpa using hz 0
              have hz1 : M' 1 1 + M' 2 1 = 0 := by simpa using hz 1
              exact hnopair' ⟨1, 2, 1, by decide, Or.inl rfl,
                by rw [one_mul, hz0]; exact dvd_zero 3,
                by rw [one_mul, hz1]; exact dvd_zero 3⟩
            · simpa using (hasNoZeroRows_iff M').mp hrows' 3
          · let Z := collapseMatrix23 * M'
            by_cases hloopZ : HasLoops Z
            · have h01 : M' 0 1 = 0 := by simpa using hZ.topRight_zero
              have hndvd0 : ¬ (3 : ℤ) ∣ Z 0 0 := fun h0 ↦ hnodiv' 0
                ⟨by simpa [Z] using h0, by change (3 : ℤ) ∣ M' 0 1; rw [h01]; exact dvd_zero 3⟩
              have he1 := mhnf_loops_firstCol_e1 Z hZ hloopZ hndvd0
              have h00 : M' 0 0 = 1 := by simpa [Z] using congrFun he1 0
              have h120 : M' 1 0 + M' 2 0 = 0 := by simpa [Z] using congrFun he1 1
              have h30 : M' 3 0 = 0 := by simpa [Z] using congrFun he1 2
              have hmod : Z 1 1 ≡ Z 2 1 [ZMOD 3] := hZ.modThree_cond.resolve_left hndvd0
              let S := swapRowMatrix (1 : Fin 4) 3
              have hS := isSignedPermMatrix_swapRowMatrix (1 : Fin 4) 3
              refine lift_color3_or_tri_left hS ?_
              exact thm_main_case_e1 (S * M')
                (not_row_three_dvd_signedPerm_mul M' hS hnodiv')
                (no_pair_three_dvd_signedPerm_mul M' hS hnopair')
                (by simp [S, swap13_4_eval, h00]) (by simp [S, swap13_4_eval, h01])
                (by simp [S, h30])
                (by simp [S, swap13_4_eval, add_comm, h120])
                (by simpa [Z, S, swap13_4_eval, add_comm] using hmod.symm)
            · by_cases hexc : IsExceptionalMHNF Z
              · by_cases hv : ∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
                    Z = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]
                · rcases hv with ⟨k, s, hk, hs, hZeq⟩
                  exact thm_main_case2_v M' hrows' hnodiv' hnopair' hk hs hZeq
                · exact thm_main_case2_exc_i_to_iv_or_vi M' hnodiv' hnopair' ⟨hexc, hv⟩
              · exact Or.inl ((colorable_three_of_isModifiedHNF_nonexceptional Z hZ hloopZ
                  hexc).of_hom (sacgGraph_collapse23_hom M' hloopZ))
        · rcases h34 with hzero | hZ
          · exfalso
            apply hzero
            rw [hasNoZeroRows_iff]
            intro i
            rcases fin3_cases i with rfl | rfl | rfl
            · simpa using (hasNoZeroRows_iff M').mp hrows' 0
            · simpa using (hasNoZeroRows_iff M').mp hrows' 1
            · by_contra! hz
              have hz0 : M' 2 0 + M' 3 0 = 0 := by simpa using hz 0
              have hz1 : M' 2 1 + M' 3 1 = 0 := by simpa using hz 1
              exact hnopair' ⟨2, 3, 1, by decide, Or.inl rfl,
                by rw [one_mul, hz0]; exact dvd_zero 3,
                by rw [one_mul, hz1]; exact dvd_zero 3⟩
          · let Z := collapseMatrix34 * M'
            by_cases hloopZ : HasLoops Z
            · have h01 : M' 0 1 = 0 := by simpa using hZ.topRight_zero
              have hndvd0 : ¬ (3 : ℤ) ∣ Z 0 0 := fun h0 ↦ hnodiv' 0
                ⟨by simpa [Z] using h0, by change (3 : ℤ) ∣ M' 0 1; rw [h01]; exact dvd_zero 3⟩
              have he1 := mhnf_loops_firstCol_e1 Z hZ hloopZ hndvd0
              have h00 : M' 0 0 = 1 := by simpa [Z] using congrFun he1 0
              have h10 : M' 1 0 = 0 := by simpa [Z] using congrFun he1 1
              have h230 : M' 2 0 + M' 3 0 = 0 := by simpa [Z] using congrFun he1 2
              have hmod : Z 1 1 ≡ Z 2 1 [ZMOD 3] := hZ.modThree_cond.resolve_left hndvd0
              exact thm_main_case_e1 M' hnodiv' hnopair' h00 h01 h10 h230
                (by simpa [Z] using hmod)
            · by_cases hexc : IsExceptionalMHNF Z
              · by_cases hv : ∃ (k : ℕ) (s : ℤ), 1 ≤ k ∧ (s = 1 ∨ s = -1) ∧
                    Z = Matrix.of ![![1, 0], ![0, -1], ![s * (3 * k), 2]]
                · rcases hv with ⟨k, s, hk, hs, hZeq⟩
                  exact thm_main_case3_v M' hrows' hnodiv' hnopair' hk hs hZeq
                · exact thm_main_case2_3_exc_i_to_iv_or_vi M' hnodiv' hnopair' ⟨hexc, hv⟩
              · exact Or.inl ((colorable_three_of_isModifiedHNF_nonexceptional Z hZ hloopZ
                  hexc).of_hom (sacgGraph_collapse34_hom M' hloopZ))
  · have hlt : Matrix.rank (M.map (Int.castRingHom ℚ)) < 2 :=
      lt_of_le_of_ne ((Matrix.rank_le_width _).trans_eq (by simp)) hrank
    exact Or.inl (case_rank_lt_two M hrows hnoloop hlt)

/-- Theorem 1.2: for a $4 \times 2$ integer matrix $M$ with no zero rows whose
SACG $X = M^{\mathrm{SACG}}$ is nonbipartite and loopless, $\chi(X) = 4$ iff `IsTriTriangleFour M`,
and $\chi(X) = 3$ otherwise. -/
theorem thm_main (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnb : ¬ (sacgGraph M).IsBipartite) (hnoloop : ¬ HasLoops M)
    (hrows : HasNoZeroRows M) :
    ((sacgGraph M).chromaticNumber = 4 ↔ IsTriTriangleFour M) ∧
      (¬ IsTriTriangleFour M → (sacgGraph M).chromaticNumber = 3) := by
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnb
  have h3le : (3 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
    rcases le_or_gt (3 : ℕ∞) (sacgGraph M).chromaticNumber with h | h
    · exact h
    · exact absurd (Order.le_of_lt_add_one
        (by simpa only [show (2 : ℕ∞) + 1 = 3 by norm_num] using h)) hnb
  have hnot3 : ¬ IsTriTriangleFour M → (sacgGraph M).chromaticNumber = 3 := fun hnot ↦ by
    have hcol3 : (sacgGraph M).Colorable 3 :=
      (thm_main_colorable_or_triTriangle M hrows hnoloop).resolve_right hnot
    have hle3 : (sacgGraph M).chromaticNumber ≤ 3 := by
      simpa only [show ((3 : ℕ) : ℕ∞) = 3 by rfl] using hcol3.chromaticNumber_le
    exact le_antisymm hle3 h3le
  refine ⟨⟨fun h4 ↦ ?_, chromaticNumber_eq_four_of_isTriTriangleFour M hnoloop⟩, hnot3⟩
  by_contra hnot
  have h3 := hnot3 hnot
  rw [h4] at h3
  exact absurd h3 (by decide)

end Papers.arxiv_2511_10813
