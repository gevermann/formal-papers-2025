module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_09165.OddAlternation
public import Papers.arxiv_2507_09165.SpectralProjection

/-!
# Stage I: Sequential Remez Algorithm and Minimax Optimality

Formalization of Stage I composite odd-polynomial minimax approximation of `signPaper` on
`[-1, -ε] ∪ [ε, 1]`, corresponding to Section 2.1 (`\label{sec:sec:stage-1}`,
`\label{eq:comp:minimax-sign}`, `\label{alg:comp:seq-remez}`, `\label{thm:comp:minimax}`) of
`arXiv:2507.09165`:
1. **Degree-1 closed form and optimal image theorem**: `bestOddError_one_pos`,
   `bestOddError_one_lt_one`, `bestOddApproximant_one_degOne`, `bestOddError_one_degOne`, and
   `(bestOddApproximant a b d 1).eval '' Set.Icc a b = Set.Icc (1 - E) (1 + E)` for all `1 ≤ d`.
2. **Stage I minimax problem**: `signDomain ε`, `compSignError`, `IsAdmissibleOddFilterList`,
   `compSignMinimaxError`, and equivalence with uniform approximation of `1` on `[ε, 1]`.
3. **Sequential Remez algorithm and Theorem 1**: `seqRemezAux`, `seqRemezFilters`, interval
   positivity and image invariants, and the minimax optimality proof
   `compSignError_seqRemezFilters_le` / `compSignError_seqRemezFilters_eq_minimax`.
4. **Degree-1 witness**: `seqRemezFilters_degOne_two_steps_witness`.

## Main declarations

`Papers.arxiv_2507_09165.bestOddError_one_pos`,
`Papers.arxiv_2507_09165.bestOddError_one_lt_one`,
`Papers.arxiv_2507_09165.bestOddApproximant_one_degOne`,
`Papers.arxiv_2507_09165.bestOddError_one_degOne`,
`Papers.arxiv_2507_09165.image_bestOddApproximant_one_eq_Icc`,
`Papers.arxiv_2507_09165.signDomain`, `Papers.arxiv_2507_09165.compSignError`,
`Papers.arxiv_2507_09165.IsAdmissibleOddFilterList`,
`Papers.arxiv_2507_09165.compSignMinimaxError`,
`Papers.arxiv_2507_09165.seqRemezAux`, `Papers.arxiv_2507_09165.seqRemezFilters`,
`Papers.arxiv_2507_09165.compSignError_seqRemezFilters_le`,
`Papers.arxiv_2507_09165.compSignError_seqRemezFilters_eq_minimax`,
`Papers.arxiv_2507_09165.seqRemezFilters_degOne_two_steps_witness`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/method_new.tex`: Stage I minimax problem `\label{eq:comp:minimax-sign}`, Algorithm 1
  `\label{alg:comp:seq-remez}` (`\label{eq:comp:remez-1}`, `\label{eq:comp:remez-2}`,
  `\label{eq:comp:update-interval}`), and Theorem 1 `\label{thm:comp:minimax}`.
-/

public section

open scoped Polynomial Real

namespace Papers.arxiv_2507_09165

/-! ### 1. Degree-1 Closed Form and Image of the Best Odd Approximant to `1` -/

section DegreeOneAndImage

/-- Strict positivity of `bestOddError a b d 1` whenever `a < b`. -/
theorem bestOddError_one_pos {a b : ℝ} (hab : a < b) (d : ℕ) :
    0 < bestOddError a b d (1 : C(Set.Icc a b, ℝ)) := by
  refine lt_of_le_of_ne (bestOddError_nonneg a b d _) ?_
  intro heq
  obtain ⟨p, hp, hperr⟩ := exists_bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))
  have hsub0 : (1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b) = 0 :=
    norm_eq_zero.mp (hperr.trans heq.symm)
  have hval : ∀ x ∈ Set.Icc a b, p.eval x = 1 := fun x hx ↦ by
    have h0 := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f ⟨x, hx⟩) hsub0
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.zero_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] at h0
    linarith
  have hinf : ({x : ℝ | p.eval x = (1 : ℝ[X]).eval x}).Infinite :=
    (Set.Icc_infinite hab).mono fun x hx ↦ by simpa using hval x hx
  have hp1 : p = 1 := Polynomial.eq_of_infinite_eval_eq p 1 hinf
  have hp0 := (mem_oddDegreeLE.mp hp).2.eval_zero
  rw [hp1, Polynomial.eval_one] at hp0
  exact one_ne_zero hp0

private lemma norm_one_sub_degOne_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(1 : C(Set.Icc a b, ℝ)) -
        ((2 / (a + b)) • Polynomial.X).toContinuousMapOn (Set.Icc a b)‖ ≤
      (b - a) / (a + b) := by
  have hab_pos : 0 < a + b := by linarith
  have hδ : 0 ≤ (b - a) / (a + b) := div_nonneg (sub_nonneg.mpr hab) hab_pos.le
  refine (ContinuousMap.norm_le _ hδ).mpr fun t ↦ ?_
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs,
    Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul, abs_le]
  have h1 : -((b - a) / (a + b)) = 1 - (2 / (a + b)) * b := by field_simp; ring
  have h2 : (b - a) / (a + b) = 1 - (2 / (a + b)) * a := by field_simp; ring
  have hlow : (2 / (a + b)) * t.1 ≤ (2 / (a + b)) * b :=
    mul_le_mul_of_nonneg_left t.2.2 (by positivity)
  have hhigh : (2 / (a + b)) * a ≤ (2 / (a + b)) * t.1 :=
    mul_le_mul_of_nonneg_left t.2.1 (by positivity)
  constructor <;> linarith

private lemma norm_one_sub_degOne_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(1 : C(Set.Icc a b, ℝ)) -
        ((2 / (a + b)) • Polynomial.X).toContinuousMapOn (Set.Icc a b)‖ =
      (b - a) / (a + b) := by
  have hab_pos : 0 < a + b := by linarith
  have hδ : 0 ≤ (b - a) / (a + b) := div_nonneg (sub_nonneg.mpr hab) hab_pos.le
  refine le_antisymm (norm_one_sub_degOne_le ha hab) ?_
  have hle := ContinuousMap.norm_coe_le_norm
    ((1 : C(Set.Icc a b, ℝ)) -
      ((2 / (a + b)) • Polynomial.X).toContinuousMapOn (Set.Icc a b)) ⟨a, le_rfl, hab⟩
  have ha_eq : ((1 : C(Set.Icc a b, ℝ)) -
      ((2 / (a + b)) • Polynomial.X).toContinuousMapOn (Set.Icc a b))
      ⟨a, le_rfl, hab⟩ = (b - a) / (a + b) := by
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul]
    field_simp; ring
  rwa [ha_eq, Real.norm_eq_abs, abs_of_nonneg hδ] at hle

/-- For `0 < a ≤ b` and `1 ≤ d`, `bestOddError a b d 1 < 1`. -/
theorem bestOddError_one_lt_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {d : ℕ} (hd : 1 ≤ d) :
    bestOddError a b d (1 : C(Set.Icc a b, ℝ)) < 1 := by
  have hab_pos : 0 < a + b := by linarith
  let p : ℝ[X] := (2 / (a + b)) • Polynomial.X
  have hp : p ∈ oddDegreeLE d := mem_oddDegreeLE.mpr ⟨Polynomial.mem_degreeLE.mpr <|
    (Polynomial.degree_smul_le _ _).trans
      (Polynomial.degree_X_le.trans (Nat.cast_le.mpr hd)), Polynomial.isOdd_X.smul _⟩
  have hlt1 : (b - a) / (a + b) < 1 := (div_lt_one hab_pos).mpr (by linarith)
  exact (bestOddError_le_of_mem_oddDegreeLE _ hp).trans_lt
    ((norm_one_sub_degOne_le ha hab).trans_lt hlt1)

/-- Equioscillation witness: on `Set.Icc a b` (`0 < a < b`), `(2 / (a + b)) • Polynomial.X`
odd-equioscillates at degree `1` for the constant function `1`. -/
theorem isOddEquioscillatingOn_one_degOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsOddEquioscillatingOn a b 1 (1 : C(Set.Icc a b, ℝ)) ((2 / (a + b)) • Polynomial.X) := by
  let p : ℝ[X] := (2 / (a + b)) • Polynomial.X
  have hp : p ∈ oddDegreeLE 1 := mem_oddDegreeLE.mpr
    ⟨Polynomial.mem_degreeLE.mpr ((Polynomial.degree_smul_le _ _).trans Polynomial.degree_X_le),
      Polynomial.isOdd_X.smul _⟩
  have hnorm : ‖(1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)‖ =
      (b - a) / (a + b) := norm_one_sub_degOne_eq ha hab.le
  refine isOddEquioscillatingOn_iff.mpr ⟨hp, ![a, b], fun k ↦ by fin_cases k <;> simp [hab.le],
    1, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hab] at hij ⊢, Or.inl rfl,
    fun k ↦ ?_⟩
  rw [hnorm]
  have hab_pos : 0 < a + b := by linarith
  fin_cases k
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- Closed-form degree-`1` best odd approximant to `1` on `Set.Icc a b` (`0 < a < b`). -/
theorem bestOddApproximant_one_degOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    bestOddApproximant a b 1 (1 : C(Set.Icc a b, ℝ)) = (2 / (a + b)) • Polynomial.X :=
  (bestOddApproximant_eq_of_isOddEquioscillatingOn ha hab
    (isOddEquioscillatingOn_one_degOne ha hab)).symm

/-- Closed-form degree-`1` best odd approximation error of `1` on `Set.Icc a b` (`0 < a < b`). -/
theorem bestOddError_one_degOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    bestOddError a b 1 (1 : C(Set.Icc a b, ℝ)) = (b - a) / (a + b) := by
  rw [← norm_sub_bestOddApproximant a b 1 (1 : C(Set.Icc a b, ℝ)),
    bestOddApproximant_one_degOne ha hab]
  exact norm_one_sub_degOne_eq ha hab.le

/-- Pointwise residual bound `|1 - p(x)| ≤ E` for `p = bestOddApproximant a b d 1` on `[a, b]`. -/
theorem abs_one_sub_eval_bestOddApproximant_one_le {a b : ℝ} (d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |1 - (bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))).eval x| ≤
      bestOddError a b d (1 : C(Set.Icc a b, ℝ)) := by
  have hcoe := ContinuousMap.norm_coe_le_norm
    ((1 : C(Set.Icc a b, ℝ)) -
      (bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))).toContinuousMapOn (Set.Icc a b))
    ⟨x, hx⟩
  rw [norm_sub_bestOddApproximant] at hcoe
  simpa only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs] using hcoe

/-- Values of `bestOddApproximant a b d 1` on `Set.Icc a b` lie in `Set.Icc (1 - E) (1 + E)`. -/
theorem eval_bestOddApproximant_one_mem_Icc {a b : ℝ} (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))).eval x ∈
      Set.Icc (1 - bestOddError a b d (1 : C(Set.Icc a b, ℝ)))
        (1 + bestOddError a b d (1 : C(Set.Icc a b, ℝ))) := by
  have hle := abs_le.mp (abs_one_sub_eval_bestOddApproximant_one_le d hx)
  exact ⟨by linarith [hle.2], by linarith [hle.1]⟩

/-- **Exact interval-image theorem**: for `0 < a < b` and any `1 ≤ d`, the image of `Set.Icc a b`
under `bestOddApproximant a b d 1` equals `Set.Icc (1 - E) (1 + E)` where
`E = bestOddError a b d 1`. -/
theorem image_bestOddApproximant_one_eq_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) {d : ℕ}
    (hd : 1 ≤ d) :
    (bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))).eval '' Set.Icc a b =
      Set.Icc (1 - bestOddError a b d (1 : C(Set.Icc a b, ℝ)))
        (1 + bestOddError a b d (1 : C(Set.Icc a b, ℝ))) := by
  set p := bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))
  set E := bestOddError a b d (1 : C(Set.Icc a b, ℝ))
  refine Set.Subset.antisymm (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ eval_bestOddApproximant_one_mem_Icc d hx)
    fun y hy ↦ ?_
  have hequiosc : IsOddEquioscillatingOn a b d (1 : C(Set.Icc a b, ℝ)) p :=
    (bestOddError_eq_norm_iff_isOddEquioscillatingOn ha hab d _
      (bestOddApproximant_mem a b d _)).mp (norm_sub_bestOddApproximant a b d _)
  obtain ⟨_, x, hx, σ, _, hσ, halt⟩ := isOddEquioscillatingOn_iff.mp hequiosc
  have hm_ge : 1 ≤ (d + 1) / 2 := by omega
  let k₀ : Fin ((d + 1) / 2 + 1) := ⟨0, by omega⟩
  let k₁ : Fin ((d + 1) / 2 + 1) := ⟨1, by omega⟩
  have h0 := halt k₀
  have h1 := halt k₁
  rw [norm_sub_bestOddApproximant] at h0 h1
  simp only [ContinuousMap.one_apply, k₀, k₁] at h0 h1
  have hex_endpoints :
      ∃ u ∈ Set.Icc a b, ∃ v ∈ Set.Icc a b, p.eval u = 1 - E ∧ p.eval v = 1 + E := by
    rcases hσ with rfl | rfl
    · refine ⟨x k₀, hx k₀, x k₁, hx k₁, ?_, ?_⟩ <;> [linarith; linarith]
    · refine ⟨x k₁, hx k₁, x k₀, hx k₀, ?_, ?_⟩ <;> [linarith; linarith]
  obtain ⟨u, hu, v, hv, hpu, hpv⟩ := hex_endpoints
  rcases le_total u v with huv | hvu
  · have hmem : y ∈ p.eval '' Set.Icc u v :=
      intermediate_value_Icc huv p.continuous.continuousOn (hpu ▸ hpv ▸ hy)
    rcases hmem with ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩, rfl⟩
  · have hmem : y ∈ p.eval '' Set.Icc v u :=
      intermediate_value_Icc' hvu p.continuous.continuousOn (hpu ▸ hpv ▸ hy)
    rcases hmem with ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hu.2⟩, rfl⟩

end DegreeOneAndImage

/-! ### 2. Stage I Sign Approximation Domain, Objective, and Admissible Filters -/

section StageOneProblem

/-- Stage I symmetric domain `[-1, -ε] ∪ [ε, 1]` on which `signPaper` is approximated. -/
def signDomain (ε : ℝ) : Set ℝ := Set.Icc (-1 : ℝ) (-ε) ∪ Set.Icc ε 1

/-- Definitional unfolding of `signDomain`. -/
theorem signDomain_def (ε : ℝ) : signDomain ε = Set.Icc (-1 : ℝ) (-ε) ∪ Set.Icc ε 1 := by rfl

/-- Membership characterization for `signDomain`. -/
@[simp, grind =]
theorem mem_signDomain_iff {ε x : ℝ} :
    x ∈ signDomain ε ↔ x ∈ Set.Icc (-1 : ℝ) (-ε) ∪ Set.Icc ε 1 := by exact .rfl

/-- Stage I sign approximation error
`sup_{x ∈ [-1, -ε] ∪ [ε, 1]} |(compPolyList fs).eval x - signPaper x|`. -/
noncomputable def compSignError (ε : ℝ) (fs : List ℝ[X]) : ℝ :=
  sSup ((fun x ↦ |(compPolyList fs).eval x - signPaper x|) '' signDomain ε)

/-- Definitional unfolding of `compSignError`. -/
theorem compSignError_def (ε : ℝ) (fs : List ℝ[X]) :
    compSignError ε fs =
      sSup ((fun x ↦ |(compPolyList fs).eval x - signPaper x|) '' signDomain ε) := by rfl

private lemma signDomain_compact_and_nonempty {ε : ℝ} (hε1 : ε ≤ 1) :
    IsCompact (signDomain ε) ∧ (signDomain ε).Nonempty :=
  ⟨isCompact_Icc.union isCompact_Icc, ⟨1, Or.inr ⟨hε1, le_rfl⟩⟩⟩

private lemma bddAbove_compSignError_image {ε : ℝ} (_hε1 : ε ≤ 1) (fs : List ℝ[X]) :
    BddAbove ((fun x ↦ |(compPolyList fs).eval x - signPaper x|) '' signDomain ε) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (min (-1 : ℝ) ε) (max (1 : ℝ) (-ε)))).bddAbove_image
      ((compPolyList fs).continuous.continuousOn.sub continuousOn_const |>.abs)
  refine ⟨M + 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : x ∈ Set.Icc (min (-1 : ℝ) ε) (max (1 : ℝ) (-ε)) := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨min_le_of_left_le h1, le_max_of_le_right h2⟩
    · exact ⟨min_le_of_right_le h1, le_max_of_le_left h2⟩
  have h1 : |(compPolyList fs).eval x - 0| ≤ M := hM ⟨x, hx1, rfl⟩
  have hs : |signPaper x| ≤ 1 := by
    rw [signPaper_def]; dsimp only; split_ifs <;> norm_num
  calc |(compPolyList fs).eval x - signPaper x|
      ≤ |(compPolyList fs).eval x| + |signPaper x| := abs_sub _ _
    _ ≤ M + 1 := add_le_add (by simpa using h1) hs

/-- `compSignError ε fs` is nonnegative for any `ε` and `fs`. -/
theorem compSignError_nonneg (ε : ℝ) (fs : List ℝ[X]) : 0 ≤ compSignError ε fs := by
  rw [compSignError_def]
  by_cases hε1 : ε ≤ 1
  · obtain ⟨_, ⟨x₀, hx₀⟩⟩ := signDomain_compact_and_nonempty hε1
    exact (abs_nonneg _).trans (le_csSup (bddAbove_compSignError_image hε1 fs) ⟨x₀, hx₀, rfl⟩)
  · have hemp : signDomain ε = ∅ := by
      ext x; simp only [mem_signDomain_iff, Set.mem_union, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_or, not_and, not_le]
      exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
    rw [hemp, Set.image_empty, Real.sSup_empty]

/-- For odd polynomial lists `fs` and `0 < ε ≤ 1`, `compSignError ε fs` equals the uniform
norm `‖1 - (compPolyList fs).toContinuousMapOn (Set.Icc ε 1)‖`. -/
theorem compSignError_eq_norm_of_isOdd {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {fs : List ℝ[X]}
    (hodd : ∀ f ∈ fs, f.IsOdd) :
    compSignError ε fs =
      ‖(1 : C(Set.Icc ε 1, ℝ)) - (compPolyList fs).toContinuousMapOn (Set.Icc ε 1)‖ :=
  sSup_eval_sub_signPaper_eq_norm hε0 hε1 (compPolyList_isOdd hodd)

/-- Pointwise bound on `signDomain ε` by `compSignError ε fs` when `ε ≤ 1`. -/
theorem abs_eval_compPolyList_sub_signPaper_le_compSignError {ε : ℝ} (hε1 : ε ≤ 1)
    (fs : List ℝ[X]) {x : ℝ} (hx : x ∈ signDomain ε) :
    |(compPolyList fs).eval x - signPaper x| ≤ compSignError ε fs :=
  le_csSup (bddAbove_compSignError_image hε1 fs) ⟨x, hx, rfl⟩

/-- Admissibility of a composite filter list `fs` against a degree budget `ds`: each `f_t` lies in
`oddDegreeLE d_t`. -/
def IsAdmissibleOddFilterList (ds : List ℕ) (fs : List ℝ[X]) : Prop :=
  List.Forall₂ (fun f d ↦ f ∈ oddDegreeLE d) fs ds

/-- Definitional unfolding of `IsAdmissibleOddFilterList`. -/
theorem isAdmissibleOddFilterList_def (ds : List ℕ) (fs : List ℝ[X]) :
    IsAdmissibleOddFilterList ds fs = List.Forall₂ (fun f d ↦ f ∈ oddDegreeLE d) fs ds := by rfl

/-- Characterization of `IsAdmissibleOddFilterList`. -/
@[simp, grind =]
theorem isAdmissibleOddFilterList_iff (ds : List ℕ) (fs : List ℝ[X]) :
    IsAdmissibleOddFilterList ds fs ↔ List.Forall₂ (fun f d ↦ f ∈ oddDegreeLE d) fs ds := by
  exact .rfl

/-- Every polynomial in an admissible odd filter list is odd. -/
theorem isOdd_of_mem_of_isAdmissibleOddFilterList {ds : List ℕ} {fs : List ℝ[X]}
    (h : IsAdmissibleOddFilterList ds fs) {f : ℝ[X]} (hf : f ∈ fs) : f.IsOdd := by
  have hall : ∀ {ds : List ℕ} {fs : List ℝ[X]},
      List.Forall₂ (fun f d ↦ f ∈ oddDegreeLE d) fs ds →
      ∀ g ∈ fs, ∃ d ∈ ds, g ∈ oddDegreeLE d := by
    intro ds fs h'
    induction h' with
    | nil => simp
    | @cons x y xs ys hxy _ ih =>
      intro g hg; rcases List.mem_cons.mp hg with rfl | hmem
      · exact ⟨y, List.mem_cons_self, hxy⟩
      · obtain ⟨d', hd', hgd⟩ := ih g hmem; exact ⟨d', List.mem_cons_of_mem _ hd', hgd⟩
  obtain ⟨d', _, hfd'⟩ := hall ((isAdmissibleOddFilterList_iff ds fs).mp h) f hf
  exact (mem_oddDegreeLE.mp hfd').2

/-- The composite polynomial of an admissible odd filter list is odd. -/
theorem isOdd_compPolyList_of_isAdmissible {ds : List ℕ} {fs : List ℝ[X]}
    (h : IsAdmissibleOddFilterList ds fs) : (compPolyList fs).IsOdd :=
  compPolyList_isOdd fun _ hf ↦ isOdd_of_mem_of_isAdmissibleOddFilterList h hf

/-- Stage I composite sign minimax infimum over admissible odd filter lists `fs` with degree
budget `ds`. -/
noncomputable def compSignMinimaxError (ε : ℝ) (ds : List ℕ) : ℝ :=
  sInf {e : ℝ | ∃ fs : List ℝ[X], IsAdmissibleOddFilterList ds fs ∧ e = compSignError ε fs}

/-- Definitional unfolding of `compSignMinimaxError`. -/
theorem compSignMinimaxError_def (ε : ℝ) (ds : List ℕ) :
    compSignMinimaxError ε ds =
      sInf {e : ℝ | ∃ fs : List ℝ[X], IsAdmissibleOddFilterList ds fs ∧ e = compSignError ε fs} :=
  by rfl

private lemma zero_list_isAdmissible (ds : List ℕ) :
    IsAdmissibleOddFilterList ds (ds.map fun _ ↦ (0 : ℝ[X])) := by
  rw [isAdmissibleOddFilterList_iff, List.forall₂_iff_get]
  refine ⟨by simp, fun i _ _ ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  exact zero_mem _

/-- `compSignMinimaxError ε ds` is nonnegative for any `ε` and `ds`. -/
theorem compSignMinimaxError_nonneg (ε : ℝ) (ds : List ℕ) : 0 ≤ compSignMinimaxError ε ds := by
  rw [compSignMinimaxError_def]
  exact le_csInf ⟨_, _, zero_list_isAdmissible ds, rfl⟩ fun _ ⟨_, _, heq⟩ ↦
    heq ▸ compSignError_nonneg ε _

/-- Any admissible odd filter list `fs` bounds `compSignMinimaxError ε ds` from above. -/
theorem compSignMinimaxError_le {ε : ℝ} {ds : List ℕ} {fs : List ℝ[X]}
    (h : IsAdmissibleOddFilterList ds fs) : compSignMinimaxError ε ds ≤ compSignError ε fs := by
  rw [compSignMinimaxError_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ compSignError_nonneg ε _⟩ ⟨fs, h, rfl⟩

end StageOneProblem

/-! ### 3. Sequential Remez Algorithm and Theorem 1 (Minimax Optimality) -/

section SequentialRemezAlgorithm

/-- Recursive implementation of Algorithm 1 (`seqRemezAux a b ds`) starting on `[a, b]` with degree
list `ds`, returning `(filters, a_final, b_final)`. -/
noncomputable def seqRemezAux (a b : ℝ) : List ℕ → List ℝ[X] × ℝ × ℝ
  | [] => ([], a, b)
  | d :: ds =>
    let f := bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))
    let e := bestOddError a b d (1 : C(Set.Icc a b, ℝ))
    let res := seqRemezAux (1 - e) (1 + e) ds
    (f :: res.1, res.2.1, res.2.2)

/-- Definitional unfolding of `seqRemezAux` on `[]`. -/
@[simp] theorem seqRemezAux_nil (a b : ℝ) : seqRemezAux a b [] = ([], a, b) := by rfl

/-- Definitional unfolding of `seqRemezAux` on `d :: ds`. -/
@[simp] theorem seqRemezAux_cons (a b : ℝ) (d : ℕ) (ds : List ℕ) :
    seqRemezAux a b (d :: ds) =
      let f := bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))
      let e := bestOddError a b d (1 : C(Set.Icc a b, ℝ))
      let res := seqRemezAux (1 - e) (1 + e) ds
      (f :: res.1, res.2.1, res.2.2) := by rfl

/-- Stage I sequential Remez composite polynomial filters `{f_1^\star, ..., f_T^\star}` generated
by Algorithm 1 on initial positive domain `[ε, 1]` with degree budget `ds`. -/
noncomputable def seqRemezFilters (ε : ℝ) (ds : List ℕ) : List ℝ[X] :=
  (seqRemezAux ε 1 ds).1

/-- Definitional unfolding of `seqRemezFilters`. -/
theorem seqRemezFilters_def (ε : ℝ) (ds : List ℕ) :
    seqRemezFilters ε ds = (seqRemezAux ε 1 ds).1 := by rfl

/-- `(seqRemezAux a b ds).1` is always an admissible odd filter list for `ds`. -/
theorem seqRemezAux_fst_isAdmissible (a b : ℝ) (ds : List ℕ) :
    IsAdmissibleOddFilterList ds (seqRemezAux a b ds).1 := by
  induction ds generalizing a b with
  | nil => simp [isAdmissibleOddFilterList_iff]
  | cons d ds ih =>
    simp only [seqRemezAux_cons, isAdmissibleOddFilterList_iff]
    exact List.Forall₂.cons (bestOddApproximant_mem a b d _) (ih _ _)

/-- `seqRemezFilters ε ds` is always an admissible odd filter list for `ds`. -/
theorem seqRemezFilters_isAdmissible (ε : ℝ) (ds : List ℕ) :
    IsAdmissibleOddFilterList ds (seqRemezFilters ε ds) :=
  seqRemezAux_fst_isAdmissible ε 1 ds

/-- **Sequential Remez interval positivity and image invariants**: starting from `0 < a < b` with
`∀ d ∈ ds, 1 ≤ d`, the terminal endpoints `(a', b') = (seqRemezAux a b ds).2` satisfy
`0 < a' < b'`, `a' + b' = 2` whenever `ds ≠ []`, and
`(compPolyList (seqRemezAux a b ds).1).eval '' Set.Icc a b = Set.Icc a' b'`. -/
theorem seqRemezAux_interval_invariants {a b : ℝ} (ha : 0 < a) (hab : a < b) {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) :
    let res := seqRemezAux a b ds
    0 < res.2.1 ∧ res.2.1 < res.2.2 ∧ (ds = [] ∨ res.2.1 + res.2.2 = 2) ∧
      (compPolyList res.1).eval '' Set.Icc a b = Set.Icc res.2.1 res.2.2 := by
  induction ds generalizing a b with
  | nil =>
    refine ⟨ha, hab, Or.inl rfl, ?_⟩
    simp [seqRemezAux_nil, compPolyList_nil]
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d List.mem_cons_self
    have hds' : ∀ d' ∈ ds, 1 ≤ d' := fun d' hd' ↦ hds d' (List.mem_cons_of_mem _ hd')
    set e := bestOddError a b d (1 : C(Set.Icc a b, ℝ))
    have he_pos : 0 < e := bestOddError_one_pos hab d
    have he_lt1 : e < 1 := bestOddError_one_lt_one ha hab.le hd
    have ha1 : 0 < 1 - e := sub_pos.mpr he_lt1
    have hab1 : 1 - e < 1 + e := by linarith
    obtain ⟨h21_pos, h21_lt, _, himg⟩ := ih ha1 hab1 hds'
    have himg_head := image_bestOddApproximant_one_eq_Icc ha hab hd
    have heval_cons : (compPolyList (seqRemezAux a b (d :: ds)).1).eval '' Set.Icc a b =
        (compPolyList (seqRemezAux (1 - e) (1 + e) ds).1).eval ''
          ((bestOddApproximant a b d (1 : C(Set.Icc a b, ℝ))).eval '' Set.Icc a b) := by
      ext y; simp only [seqRemezAux_cons, Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hcomp : (compPolyList (bestOddApproximant a b d 1 ::
            (seqRemezAux (1 - e) (1 + e) ds).1)).eval x =
            (compPolyList (seqRemezAux (1 - e) (1 + e) ds).1).eval
              ((bestOddApproximant a b d 1).eval x) := by
          simp only [compPolyList_eval, List.foldl_cons]
        exact ⟨_, ⟨x, hx, rfl⟩, hcomp.symm⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        simp only [compPolyList_eval, List.foldl_cons]; rfl
    have hsum : (seqRemezAux a b (d :: ds)).2.1 + (seqRemezAux a b (d :: ds)).2.2 = 2 := by
      cases ds with
      | nil => simp [seqRemezAux_cons, seqRemezAux_nil]; ring
      | cons d₂ ds₂ =>
        obtain ⟨_, _, hsum_tail, _⟩ := ih ha1 hab1 hds'
        rcases hsum_tail with hnil | h2
        · exact absurd hnil (List.cons_ne_nil _ _)
        · simpa [seqRemezAux_cons] using h2
    refine ⟨h21_pos, h21_lt, Or.inr hsum, ?_⟩
    rw [himg_head] at heval_cons
    simpa [seqRemezAux_cons] using heval_cons.trans himg

private lemma norm_one_sub_compPolyList_eq_of_image {a b a' b' : ℝ}
    (ha' : 0 < a') (hab' : a' < b') (hsum : a' + b' = 2) {p : ℝ[X]}
    (himg : p.eval '' Set.Icc a b = Set.Icc a' b') :
    ‖(1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)‖ = (b' - a') / 2 ∧
      (b' - a') / 2 < 1 := by
  have hradius : 0 ≤ (b' - a') / 2 := by linarith
  have hlt1 : (b' - a') / 2 < 1 := by linarith
  have hnorm_le :
      ‖(1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)‖ ≤ (b' - a') / 2 := by
    refine (ContinuousMap.norm_le _ hradius).mpr fun x ↦ ?_
    have hx_mem : p.eval x.1 ∈ Set.Icc a' b' := himg ▸ ⟨x.1, x.2, rfl⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx_mem.1, hx_mem.2]
  have hex : ∃ x ∈ Set.Icc a b, p.eval x = a' := by
    have ha'_mem : a' ∈ Set.Icc a' b' := ⟨le_rfl, hab'.le⟩
    rw [← himg] at ha'_mem; exact ha'_mem
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hex
  have hcoe := ContinuousMap.norm_coe_le_norm
    ((1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)) ⟨x₀, hx₀⟩
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply, Real.norm_eq_abs, hx₀_eq] at hcoe
  have h1a' : |1 - a'| = (b' - a') / 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [h1a'] at hcoe
  exact ⟨le_antisymm hnorm_le hcoe, hlt1⟩

private lemma compact_Icc_image_eq_Icc {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) :
    ∃ m M : ℝ, m ≤ M ∧ p.eval '' Set.Icc a b = Set.Icc m M := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne p.continuous.continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne p.continuous.continuousOn
  refine ⟨p.eval x_min, p.eval x_max, hmin hx_max, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨hmin hx, hmax hx⟩
  · intro y hy
    rcases le_total x_min x_max with hlr | hrl
    · obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc hlr p.continuous.continuousOn hy
      exact ⟨t, ⟨hx_min.1.trans ht.1, ht.2.trans hx_max.2⟩, hpt⟩
    · obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc' hrl p.continuous.continuousOn hy
      exact ⟨t, ⟨hx_max.1.trans ht.1, ht.2.trans hx_min.2⟩, hpt⟩

private lemma seqRemezAux_norm_le_general :
    ∀ (ds : List ℕ) {a b : ℝ}, 0 < a → a < b → (∀ d ∈ ds, 1 ≤ d) →
      ∀ {gs : List ℝ[X]}, IsAdmissibleOddFilterList ds gs →
        ‖(1 : C(Set.Icc a b, ℝ)) -
            (compPolyList (seqRemezAux a b ds).1).toContinuousMapOn (Set.Icc a b)‖ ≤
          ‖(1 : C(Set.Icc a b, ℝ)) -
            (compPolyList gs).toContinuousMapOn (Set.Icc a b)‖ := by
  intro ds
  induction ds with
  | nil =>
    intro a b _ _ _ gs hgs
    have hnil : gs = [] :=
      List.forall₂_nil_right_iff.mp ((isAdmissibleOddFilterList_iff [] gs).mp hgs)
    subst hnil; simp [seqRemezAux_nil]
  | cons d₁ tail ih =>
    intro a b ha hab hds gs hgs
    have hd₁ : 1 ≤ d₁ := hds d₁ List.mem_cons_self
    have htail : ∀ d ∈ tail, 1 ≤ d := fun d hd ↦ hds d (List.mem_cons_of_mem _ hd)
    cases tail with
    | nil =>
      rcases (isAdmissibleOddFilterList_iff [d₁] gs).mp hgs with _ | ⟨hg₁, hnil⟩
      case cons g₁ gs' =>
        have hgs'_nil : gs' = [] := List.forall₂_nil_right_iff.mp hnil
        subst hgs'_nil
        simp only [seqRemezAux_cons, seqRemezAux_nil, compPolyList_singleton,
          norm_sub_bestOddApproximant]
        exact bestOddError_le_of_mem_oddDegreeLE _ hg₁
    | cons d₂ ds'' =>
      have hds₂ : ∀ d ∈ d₂ :: ds'', 1 ≤ d := htail
      obtain ⟨g₁, gs₁, hg₁, hgs₁, rfl⟩ := List.forall₂_cons_right_iff.mp
        ((isAdmissibleOddFilterList_iff (d₁ :: d₂ :: ds'') gs).mp hgs)
      obtain ⟨g₂, gs'', hg₂, hgs'', rfl⟩ := List.forall₂_cons_right_iff.mp hgs₁
      set f₁ := bestOddApproximant a b d₁ (1 : C(Set.Icc a b, ℝ))
      set e₁ := bestOddError a b d₁ (1 : C(Set.Icc a b, ℝ))
      have he₁_pos : 0 < e₁ := bestOddError_one_pos hab d₁
      have he₁_lt1 : e₁ < 1 := bestOddError_one_lt_one ha hab.le hd₁
      have ha₁ : 0 < 1 - e₁ := sub_pos.mpr he₁_lt1
      have hab₁ : 1 - e₁ < 1 + e₁ := by linarith
      obtain ⟨ha'_pos, ha'b', hsum', himg_seq⟩ :=
        seqRemezAux_interval_invariants ha hab hds
      rcases hsum' with hnil | h2
      · exact absurd hnil (List.cons_ne_nil _ _)
      obtain ⟨hseq_norm_eq, hseq_lt1⟩ :=
        norm_one_sub_compPolyList_eq_of_image ha'_pos ha'b' h2 himg_seq
      obtain ⟨m, M, hmM, himg_g₁⟩ := compact_Icc_image_eq_Icc hab.le g₁
      by_cases hzero : 0 ∈ Set.Icc m M
      · rw [← himg_g₁] at hzero
        obtain ⟨x₀, hx₀, hx₀_eq⟩ := hzero
        have hcomp0 : (compPolyList (g₁ :: g₂ :: gs'')).eval x₀ = 0 := by
          rw [compPolyList_eval]
          nth_rw 1 [List.foldl_cons]
          have hodd_tail : (compPolyList (g₂ :: gs'')).IsOdd :=
            isOdd_compPolyList_of_isAdmissible
              ((isAdmissibleOddFilterList_iff (d₂ :: ds'') (g₂ :: gs'')).mpr
                (List.Forall₂.cons hg₂ hgs''))
          dsimp only at hx₀_eq
          rw [hx₀_eq, ← compPolyList_eval]
          exact hodd_tail.eval_zero
        have hcoe := ContinuousMap.norm_coe_le_norm
          ((1 : C(Set.Icc a b, ℝ)) -
            (compPolyList (g₁ :: g₂ :: gs'')).toContinuousMapOn (Set.Icc a b)) ⟨x₀, hx₀⟩
        simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
          Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs,
          hcomp0, sub_zero, abs_one] at hcoe
        linarith
      · have hnonzero : 0 < m ∨ M < 0 := by
          by_contra! hle; exact hzero ⟨hle.1, hle.2⟩
        have hex_pos_pair : ∃ (g₁' g₂' : ℝ[X]) (m' M' : ℝ), 0 < m' ∧ m' ≤ M' ∧
            g₁' ∈ oddDegreeLE d₁ ∧ g₂' ∈ oddDegreeLE d₂ ∧
            g₂'.comp g₁' = g₂.comp g₁ ∧ g₁'.eval '' Set.Icc a b = Set.Icc m' M' := by
          rcases hnonzero with hm_pos | hM_neg
          · exact ⟨g₁, g₂, m, M, hm_pos, hmM, hg₁, hg₂, rfl, himg_g₁⟩
          · refine ⟨-g₁, -g₂, -M, -m, neg_pos.mpr hM_neg, neg_le_neg hmM, neg_mem hg₁, neg_mem hg₂,
              Polynomial.funext fun x ↦ ?_, ?_⟩
            · simp only [Polynomial.eval_comp, Polynomial.eval_neg]
              have hodd2 := (mem_oddDegreeLE.mp hg₂).2.eval_neg (g₁.eval x)
              linarith
            · ext y; simp only [Set.mem_image, Set.mem_Icc, Polynomial.eval_neg]
              constructor
              · rintro ⟨x, hx, rfl⟩
                have hmem : g₁.eval x ∈ Set.Icc m M := himg_g₁ ▸ ⟨x, hx, rfl⟩
                exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
              · intro hy
                have hmem : -y ∈ g₁.eval '' Set.Icc a b := by
                  rw [himg_g₁]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
                obtain ⟨x, hx, hgx⟩ := hmem
                exact ⟨x, hx, by linarith⟩
        obtain ⟨g₁', g₂', m', M', hm'_pos, hm'M', hg₁', hg₂', hcomp_eq, himg_g₁'⟩ := hex_pos_pair
        have hm'M'_pos : 0 < m' + M' := by linarith
        let α : ℝ := 2 / (m' + M')
        have hα_pos : 0 < α := by positivity
        have hp_mem : α • g₁' ∈ oddDegreeLE d₁ := Submodule.smul_mem _ α hg₁'
        have hp_bound : ‖(1 : C(Set.Icc a b, ℝ)) -
            (α • g₁').toContinuousMapOn (Set.Icc a b)‖ ≤ (M' - m') / (m' + M') := by
          refine (ContinuousMap.norm_le _ (div_nonneg (sub_nonneg.mpr hm'M') hm'M'_pos.le)).mpr
            fun x ↦ ?_
          have hmem : g₁'.eval x.1 ∈ Set.Icc m' M' := himg_g₁' ▸ ⟨x.1, x.2, rfl⟩
          simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
            Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs,
            Polynomial.eval_smul, smul_eq_mul, abs_le]
          have h1 : α * m' = 1 - (M' - m') / (m' + M') := by dsimp only [α]; field_simp; ring
          have h2 : α * M' = 1 + (M' - m') / (m' + M') := by dsimp only [α]; field_simp; ring
          have hlo : α * m' ≤ α * g₁'.eval x.1 := mul_le_mul_of_nonneg_left hmem.1 hα_pos.le
          have hhi : α * g₁'.eval x.1 ≤ α * M' := mul_le_mul_of_nonneg_left hmem.2 hα_pos.le
          constructor <;> linarith
        have he₁_le : e₁ ≤ (M' - m') / (m' + M') :=
          (bestOddError_le_of_mem_oddDegreeLE _ hp_mem).trans hp_bound
        have hcross : e₁ * (m' + M') ≤ M' - m' := (le_div_iff₀ hm'M'_pos).mp he₁_le
        let lam : ℝ := m' / (1 - e₁)
        have hlam_pos : 0 < lam := div_pos hm'_pos ha₁
        have hlam_lo : lam * (1 - e₁) = m' := div_mul_cancel₀ m' ha₁.ne'
        have hlam_hi : lam * (1 + e₁) ≤ M' := by
          rw [show lam * (1 + e₁) = (m' * (1 + e₁)) / (1 - e₁) by dsimp only [lam]; ring,
            div_le_iff₀ ha₁]
          linarith
        have hscaled_mem : ∀ y ∈ Set.Icc (1 - e₁) (1 + e₁), lam * y ∈ g₁'.eval '' Set.Icc a b := by
          intro y hy
          rw [himg_g₁']
          exact ⟨hlam_lo ▸ mul_le_mul_of_nonneg_left hy.1 hlam_pos.le,
            (mul_le_mul_of_nonneg_left hy.2 hlam_pos.le).trans hlam_hi⟩
        let h₂ : ℝ[X] := g₂'.comp (Polynomial.C lam * Polynomial.X)
        have hlin_deg1 : (Polynomial.C lam * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
          rw [Polynomial.C_mul']
          exact (Polynomial.degree_smul_le _ _).trans Polynomial.degree_X_le
        have hh₂_deg : h₂ ∈ Polynomial.degreeLE ℝ (d₂ : ℕ) := by
          dsimp only [h₂]
          rw [Polynomial.comp_eq_aeval, g₂'.as_sum_support_C_mul_X_pow, map_sum]
          refine Submodule.sum_mem _ fun i hi ↦ ?_
          have hid₂ : i ≤ d₂ := by
            by_contra hlt
            exact (Polynomial.mem_support_iff.mp hi) <| Polynomial.coeff_eq_zero_of_degree_lt <|
              (Polynomial.mem_degreeLE.mp (mem_oddDegreeLE.mp hg₂').1).trans_lt
                (Nat.cast_lt.mpr (Nat.lt_of_not_ge hlt))
          have hlin_deg : (Polynomial.C lam * Polynomial.X) ^ i ∈
              Polynomial.degreeLE ℝ (d₂ : ℕ) := by
            rw [Polynomial.mem_degreeLE]
            calc ((Polynomial.C lam * Polynomial.X) ^ i).degree
                ≤ i • (Polynomial.C lam * Polynomial.X).degree := Polynomial.degree_pow_le _ _
              _ ≤ i • (1 : WithBot ℕ) := nsmul_le_nsmul_right hlin_deg1 i
              _ = (i : WithBot ℕ) := by simp
              _ ≤ (d₂ : WithBot ℕ) := Nat.cast_le.mpr hid₂
          simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using
            Submodule.smul_mem _ _ hlin_deg
        have hh₂_odd : h₂.IsOdd := (mem_oddDegreeLE.mp hg₂').2.comp_isOdd
          (by rw [Polynomial.C_mul']; exact Polynomial.isOdd_X.smul _)
        have hh₂_mem : h₂ ∈ oddDegreeLE d₂ := mem_oddDegreeLE.mpr ⟨hh₂_deg, hh₂_odd⟩
        have htail_adm : IsAdmissibleOddFilterList (d₂ :: ds'') (h₂ :: gs'') :=
          (isAdmissibleOddFilterList_iff (d₂ :: ds'') (h₂ :: gs'')).mpr
            (List.Forall₂.cons hh₂_mem hgs'')
        have hih := ih ha₁ hab₁ htail htail_adm
        have hcomp_tail_eq : ‖(1 : C(Set.Icc (1 - e₁) (1 + e₁), ℝ)) -
            (compPolyList (seqRemezAux (1 - e₁) (1 + e₁) (d₂ :: ds'')).1).toContinuousMapOn
              (Set.Icc (1 - e₁) (1 + e₁))‖ =
            ‖(1 : C(Set.Icc a b, ℝ)) -
              (compPolyList (seqRemezAux a b (d₁ :: d₂ :: ds'')).1).toContinuousMapOn
                (Set.Icc a b)‖ := by
          obtain ⟨h21_pos, h21_lt, h21_sum, h21_img⟩ :=
            seqRemezAux_interval_invariants ha₁ hab₁ htail
          rcases h21_sum with hnil | h21_2
          · exact absurd hnil (List.cons_ne_nil _ _)
          obtain ⟨hnorm_tail, _⟩ :=
            norm_one_sub_compPolyList_eq_of_image h21_pos h21_lt h21_2 h21_img
          simpa [seqRemezAux_cons] using hnorm_tail.trans hseq_norm_eq.symm
        have hhs_le_gs : ‖(1 : C(Set.Icc (1 - e₁) (1 + e₁), ℝ)) -
            (compPolyList (h₂ :: gs'')).toContinuousMapOn (Set.Icc (1 - e₁) (1 + e₁))‖ ≤
            ‖(1 : C(Set.Icc a b, ℝ)) -
              (compPolyList (g₁ :: g₂ :: gs'')).toContinuousMapOn (Set.Icc a b)‖ := by
          refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ ?_
          obtain ⟨x, hx, hgx⟩ := hscaled_mem y.1 y.2
          have heval_match : (compPolyList (h₂ :: gs'')).eval y.1 =
              (compPolyList (g₁ :: g₂ :: gs'')).eval x := by
            simp only [compPolyList_eval, List.foldl_cons, h₂, Polynomial.eval_comp,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hgx]
            have h12 : g₂'.eval (g₁'.eval x) = g₂.eval (g₁.eval x) := by
              simpa [Polynomial.eval_comp] using congrArg (fun q : ℝ[X] ↦ q.eval x) hcomp_eq
            rw [h12]
          have hcoe := ContinuousMap.norm_coe_le_norm
            ((1 : C(Set.Icc a b, ℝ)) -
              (compPolyList (g₁ :: g₂ :: gs'')).toContinuousMapOn (Set.Icc a b)) ⟨x, hx⟩
          simpa only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
            Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs,
            heval_match] using hcoe
        exact hcomp_tail_eq.symm.trans_le (hih.trans hhs_le_gs)

/-- **Theorem 1 (Minimax Optimality of Sequential Remez)**: for any `ε ∈ (0, 1)`, degree budget
`ds` with `1 ≤ d` for every `d ∈ ds`, and admissible odd filter list `gs` matching `ds`,
`compSignError ε (seqRemezFilters ε ds) ≤ compSignError ε gs`. -/
theorem compSignError_seqRemezFilters_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) {gs : List ℝ[X]} (hgs : IsAdmissibleOddFilterList ds gs) :
    compSignError ε (seqRemezFilters ε ds) ≤ compSignError ε gs := by
  rw [seqRemezFilters_def,
    compSignError_eq_norm_of_isOdd hε0 hε1.le
      (fun _ hf ↦ isOdd_of_mem_of_isAdmissibleOddFilterList
        (seqRemezAux_fst_isAdmissible ε 1 ds) hf),
    compSignError_eq_norm_of_isOdd hε0 hε1.le
      (fun _ hf ↦ isOdd_of_mem_of_isAdmissibleOddFilterList hgs hf)]
  exact seqRemezAux_norm_le_general ds hε0 hε1 hds hgs

/-- **Theorem 1 (Infimum Attainment)**: `seqRemezFilters ε ds` achieves the Stage I minimax
infimum `compSignMinimaxError ε ds`. -/
theorem compSignError_seqRemezFilters_eq_minimax {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) :
    compSignError ε (seqRemezFilters ε ds) = compSignMinimaxError ε ds :=
  le_antisymm
    (le_csInf ⟨_, _, seqRemezFilters_isAdmissible ε ds, rfl⟩ fun _ ⟨_, hgs, heq⟩ ↦
      heq ▸ compSignError_seqRemezFilters_le hε0 hε1 hds hgs)
    (compSignMinimaxError_le (seqRemezFilters_isAdmissible ε ds))

/-- Concrete two-step degree-1 witness for Stage I sequential Remez on `ε = 1 / 3`,
`ds = [1, 1]`: `seqRemezFilters (1 / 3) [1, 1] = [(3 / 2 : ℝ) • Polynomial.X, Polynomial.X]`
achieving exact minimax sign error `1 / 2`. -/
theorem seqRemezFilters_degOne_two_steps_witness :
    seqRemezFilters (1 / 3) [1, 1] = [(3 / 2 : ℝ) • Polynomial.X, Polynomial.X] ∧
      IsAdmissibleOddFilterList [1, 1] (seqRemezFilters (1 / 3) [1, 1]) ∧
      compSignError (1 / 3) (seqRemezFilters (1 / 3) [1, 1]) = 1 / 2 ∧
      compSignMinimaxError (1 / 3) [1, 1] = 1 / 2 := by
  have ha1 : (0 : ℝ) < 1 / 3 := by norm_num
  have hab1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hf1 : bestOddApproximant (1 / 3) 1 1 (1 : C(Set.Icc (1 / 3 : ℝ) 1, ℝ)) =
      (3 / 2 : ℝ) • Polynomial.X := by
    rw [bestOddApproximant_one_degOne ha1 hab1]; norm_num
  have he1 : bestOddError (1 / 3) 1 1 (1 : C(Set.Icc (1 / 3 : ℝ) 1, ℝ)) = 1 / 2 := by
    rw [bestOddError_one_degOne ha1 hab1]; norm_num
  have ha2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hab2 : (1 / 2 : ℝ) < 3 / 2 := by norm_num
  have hf2 : bestOddApproximant (1 / 2) (3 / 2) 1 (1 : C(Set.Icc (1 / 2 : ℝ) (3 / 2), ℝ)) =
      Polynomial.X := by
    rw [bestOddApproximant_one_degOne ha2 hab2]
    have hcoeff : (2 : ℝ) / ((1 / 2 : ℝ) + 3 / 2) = 1 := by norm_num
    rw [hcoeff, one_smul]
  have he2 : bestOddError (1 / 2) (3 / 2) 1 (1 : C(Set.Icc (1 / 2 : ℝ) (3 / 2), ℝ)) = 1 / 2 := by
    rw [bestOddError_one_degOne ha2 hab2]; norm_num
  have hseq : seqRemezFilters (1 / 3) [1, 1] = [(3 / 2 : ℝ) • Polynomial.X, Polynomial.X] := by
    rw [seqRemezFilters_def, seqRemezAux_cons]
    dsimp only
    rw [hf1, he1]
    simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, seqRemezAux_cons, seqRemezAux_nil]
    rw [hf2]
  have hadm := seqRemezFilters_isAdmissible (1 / 3) [1, 1]
  have herr : compSignError (1 / 3) (seqRemezFilters (1 / 3) [1, 1]) = 1 / 2 := by
    rw [compSignError_eq_norm_of_isOdd ha1 hab1.le
      (fun _ hf ↦ isOdd_of_mem_of_isAdmissibleOddFilterList hadm hf), hseq]
    have hcomp : compPolyList [(3 / 2 : ℝ) • Polynomial.X, Polynomial.X] =
        (3 / 2 : ℝ) • Polynomial.X := by
      simp [compPolyList_def]
    rw [hcomp, show (3 / 2 : ℝ) = 2 / (1 / 3 + 1) by norm_num,
      norm_one_sub_degOne_eq ha1 hab1.le]
    norm_num
  have hmin : compSignMinimaxError (1 / 3) [1, 1] = 1 / 2 := by
    rw [← compSignError_seqRemezFilters_eq_minimax ha1 hab1]
    · exact herr
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> norm_num
  exact ⟨hseq, hadm, herr, hmin⟩

end SequentialRemezAlgorithm

end Papers.arxiv_2507_09165
