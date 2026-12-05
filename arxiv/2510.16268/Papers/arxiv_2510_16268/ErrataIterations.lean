module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.IterativeSchemes

/-!
# Counterexamples for Literal Three-Map Modified Mann and Ishikawa Schemes

Formal counterexamples and bundled disproof theorems demonstrating that the literal three-map
modified Mann and modified Ishikawa iterative schemes of Definitions 1.13–1.14 in
`D_Ratna_Babu.tex` (`arXiv:2510.16268v1`) need not converge under
the stated hypotheses of Theorems 2.6 and 2.7.

## Main declarations

- **Bijective involution model on $\mathbb{R}$**: `err3T`, `err3f`, `err3g`, `err3Alpha`,
  `err3Beta`, `isFGWeaklyContractive_err3`, `weaklyCompatible_err3T_err3f`,
  `weaklyCompatible_err3T_err3g`, `closure_range_err3T_subset_err3f`,
  `closure_range_err3T_subset_err3g`, `isComplete_closure_range_err3T`, `convex_range_err3f`,
  `convex_range_err3g`, `err3Alpha_mem_Icc`, `err3Beta_mem_Icc`, `not_summable_err3Alpha`,
  `not_summable_mul_err3Alpha_err3Beta`, `err3_unique_commonFixedPt`, `err3MannX`, `err3MannY`,
  `err3MannX_zero`, `isModifiedMann3_err3`, `err3MannY_even`, `err3MannY_odd`,
  `not_tendsto_err3MannY`, `err3IshX`, `err3IshY`, `err3IshZ`, `err3IshV`, `err3IshX_zero`,
  `isModifiedIshikawa3_err3`, `err3IshZ_even`, `err3IshZ_odd`, `not_tendsto_err3IshZ`.
- **Smooth polynomial model on $\mathbb{R}$**: `err3PolyG`, `continuous_err3PolyG`,
  `isFGWeaklyContractive_err3Poly`, `weaklyCompatible_err3T_err3PolyG`,
  `closure_range_err3T_subset_err3PolyG`, `convex_range_err3PolyG`, `err3Poly_unique_commonFixedPt`,
  `err3PolyEvenX`, `err3PolyMannX`, `err3PolyMannY`, `err3PolyMannX_zero`,
  `isModifiedMann3_err3Poly`, `err3PolyMannY_even_mem`, `err3PolyMannY_odd_mem`,
  `not_tendsto_err3PolyMannY`.
- **Bundled literal disproofs**: `disproof_literal_theorem26`,
  `disproof_literal_theorem26_continuous`, `disproof_literal_theorem27`.

## Source correspondence

- `D_Ratna_Babu.tex` (`arXiv:2510.16268v1`):
  - Definitions 1.13–1.14 (lines 238–265), Theorem 2.6 (lines 653–745), and Theorem 2.7
    (lines 747–751): `err3T`, `err3f`, `err3g`, `err3Alpha`, `err3Beta`, `err3MannX`, `err3MannY`,
    `err3IshX`, `err3IshY`, `err3IshZ`, `err3IshV`, `err3PolyG`, `err3PolyMannX`, `err3PolyMannY`,
    `not_tendsto_err3MannY`, `not_tendsto_err3IshZ`, `not_tendsto_err3PolyMannY`,
    `disproof_literal_theorem26`, `disproof_literal_theorem26_continuous`,
    `disproof_literal_theorem27`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Metric Set
open scoped Topology

/-! ### Non-convergent literal modified Mann and Ishikawa iterations on $\mathbb{R}$ -/

section Discrepancy3

private lemma tendsto_even_and_odd {u : ℕ → ℝ} {l : ℝ} (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n ↦ u (2 * n)) atTop (𝓝 l) ∧
      Tendsto (fun n ↦ u (2 * n + 1)) atTop (𝓝 l) :=
  ⟨hu.comp (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n)
     (fun _ ↦ by dsimp; omega) tendsto_id),
   hu.comp (tendsto_atTop_mono (f := id) (g := fun n ↦ 2 * n + 1)
     (fun _ ↦ by dsimp; omega) tendsto_id)⟩

private lemma not_exists_tendsto_of_even_odd_eq {u : ℕ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (heven : ∀ n, u (2 * n) = a) (hodd : ∀ n, u (2 * n + 1) = b) :
    ¬ ∃ l, Tendsto u atTop (𝓝 l) := by
  rintro ⟨l, hu⟩
  obtain ⟨hte, hto⟩ := tendsto_even_and_odd hu
  have hla : l = a := tendsto_nhds_unique hte (by simpa only [heven] using tendsto_const_nhds)
  have hlb : l = b := tendsto_nhds_unique hto (by simpa only [hodd] using tendsto_const_nhds)
  exact hab (hla.symm.trans hlb)

/-- Constant zero self-map $T(x) = 0$ on $\mathbb{R}$. -/
def err3T : ℝ → ℝ := fun _ ↦ 0

/-- Unfolding identity for `err3T`. -/
lemma err3T_def : err3T = fun _ : ℝ ↦ 0 := by rfl

/-- Evaluation formula for `err3T x`. -/
@[simp, grind =]
lemma err3T_apply (x : ℝ) : err3T x = 0 := by rfl

/-- Identity companion map $f = \mathrm{id}$ on $\mathbb{R}$. -/
def err3f : ℝ → ℝ := id

/-- Unfolding identity for `err3f`. -/
lemma err3f_def : err3f = (id : ℝ → ℝ) := by rfl

/-- Evaluation formula for `err3f x`. -/
@[simp, grind =]
lemma err3f_apply (x : ℝ) : err3f x = x := by rfl

/-- Bijective involution $g : \mathbb{R} \to \mathbb{R}$ sending $0 \mapsto 0$ and $x \mapsto 1/x$
for $x \neq 0$. -/
noncomputable def err3g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1 / x

/-- Unfolding identity for `err3g`. -/
lemma err3g_def : err3g = fun x : ℝ ↦ if x = 0 then 0 else 1 / x := by rfl

/-- Evaluation formula for `err3g x`. -/
@[simp, grind =]
lemma err3g_apply (x : ℝ) : err3g x = if x = 0 then 0 else 1 / x := by rfl

/-- Constant step-size sequence $\alpha_n = 1/2$. -/
noncomputable def err3Alpha : ℕ → ℝ := fun _ ↦ 1 / 2

/-- Unfolding identity for `err3Alpha`. -/
lemma err3Alpha_def : err3Alpha = fun _ : ℕ ↦ (1 / 2 : ℝ) := by rfl

/-- Evaluation formula for `err3Alpha n`. -/
@[simp, grind =]
lemma err3Alpha_apply (n : ℕ) : err3Alpha n = 1 / 2 := by rfl

/-- Constant auxiliary step-size sequence $\beta_n = 1/2$. -/
noncomputable def err3Beta : ℕ → ℝ := fun _ ↦ 1 / 2

/-- Unfolding identity for `err3Beta`. -/
lemma err3Beta_def : err3Beta = fun _ : ℕ ↦ (1 / 2 : ℝ) := by rfl

/-- Evaluation formula for `err3Beta n`. -/
@[simp, grind =]
lemma err3Beta_apply (n : ℕ) : err3Beta n = 1 / 2 := by rfl

private lemma isFGWeaklyContractive_err3T (f g : ℝ → ℝ) :
    IsFGWeaklyContractive err3T f g := by
  rw [isFGWeaklyContractive_iff]
  refine ⟨fun t ↦ (1 / 2 : ℝ) * t, isWeakContractionFun_const_mul (by norm_num), fun x y ↦ ?_⟩
  simp only [err3T_apply, dist_self, le_min_iff]
  exact ⟨by linarith [dist_nonneg (x := f x) (y := g y)],
    by linarith [dist_nonneg (x := g x) (y := f y)]⟩

private lemma closure_range_err3T_eq : closure (range err3T) = ({0} : Set ℝ) := by
  have hrange : range err3T = ({0} : Set ℝ) := by
    ext y
    simp only [mem_range, err3T_apply, mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
  rw [hrange, isClosed_singleton.closure_eq]

/-- `err3T` is `(err3f, err3g)`-weakly contractive on $\mathbb{R}$ with linear control function
$\psi(t) = t / 2$. -/
theorem isFGWeaklyContractive_err3 : IsFGWeaklyContractive err3T err3f err3g :=
  isFGWeaklyContractive_err3T err3f err3g

/-- The pair `(err3T, err3f)` is weakly compatible on $\mathbb{R}$. -/
theorem weaklyCompatible_err3T_err3f : Function.WeaklyCompatible err3T err3f := by
  rw [err3f_def]
  exact Function.weaklyCompatible_id_right err3T

/-- The pair `(err3T, err3g)` is weakly compatible on $\mathbb{R}$. -/
theorem weaklyCompatible_err3T_err3g : Function.WeaklyCompatible err3T err3g := by
  rw [Function.weaklyCompatible_iff]
  intro x _
  simp [err3T_apply, err3g_apply]

/-- The closure of `Set.range err3T` is contained in `Set.range err3f`. -/
theorem closure_range_err3T_subset_err3f : closure (range err3T) ⊆ range err3f := by
  rw [closure_range_err3T_eq, singleton_subset_iff]
  exact ⟨0, by simp⟩

/-- The closure of `Set.range err3T` is contained in `Set.range err3g`. -/
theorem closure_range_err3T_subset_err3g : closure (range err3T) ⊆ range err3g := by
  rw [closure_range_err3T_eq, singleton_subset_iff]
  exact ⟨0, by simp⟩

/-- The closure of `Set.range err3T` is a complete subset of $\mathbb{R}$. -/
theorem isComplete_closure_range_err3T : IsComplete (closure (range err3T)) :=
  isClosed_closure.isComplete

/-- `Set.range err3f` is convex over $\mathbb{R}$. -/
theorem convex_range_err3f : Convex ℝ (range err3f) := by
  rw [err3f_def, range_id]
  exact convex_univ

/-- `err3g` is an involution on $\mathbb{R}$, hence surjective with convex range `Set.univ`. -/
theorem convex_range_err3g : Convex ℝ (range err3g) := by
  have hsurj : Surjective err3g := fun y ↦ ⟨err3g y, by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [hy]⟩
  rw [hsurj.range_eq]
  exact convex_univ

/-- Every step size `err3Alpha n` lies in $[0, 1]$. -/
theorem err3Alpha_mem_Icc (n : ℕ) : 0 ≤ err3Alpha n ∧ err3Alpha n ≤ 1 := by
  simp only [err3Alpha_apply]
  constructor <;> norm_num

/-- Every step size `err3Beta n` lies in $[0, 1]$. -/
theorem err3Beta_mem_Icc (n : ℕ) : 0 ≤ err3Beta n ∧ err3Beta n ≤ 1 := by
  simp only [err3Beta_apply]
  constructor <;> norm_num

/-- The constant step-size sequence `err3Alpha` satisfies $\sum_{n=0}^{\infty} \alpha_n = \infty$
(`¬ Summable err3Alpha`). -/
theorem not_summable_err3Alpha : ¬ Summable err3Alpha := by
  intro h
  have h0 : (1 / 2 : ℝ) = 0 :=
    tendsto_nhds_unique (by simpa only [err3Alpha_def] using tendsto_const_nhds)
      h.tendsto_atTop_zero
  norm_num at h0

/-- The product step-size sequence `fun n ↦ err3Alpha n * err3Beta n` is not summable. -/
theorem not_summable_mul_err3Alpha_err3Beta :
    ¬ Summable (fun n ↦ err3Alpha n * err3Beta n) := by
  intro h
  have hconst : (fun n ↦ err3Alpha n * err3Beta n) = fun _ : ℕ ↦ (1 / 4 : ℝ) := by
    ext n
    norm_num
  have h0 : (1 / 4 : ℝ) = 0 :=
    tendsto_nhds_unique (by simpa only [hconst] using tendsto_const_nhds) h.tendsto_atTop_zero
  norm_num at h0

/-- Zero is the unique common fixed point of `err3T`, `err3f`, and `err3g` on $\mathbb{R}$. -/
theorem err3_unique_commonFixedPt :
    ∃! z : ℝ, err3T z = z ∧ err3f z = z ∧ err3g z = z :=
  ⟨0, by simp, fun z ⟨hTz, _, _⟩ ↦ by simpa using hTz.symm⟩

/-- Periodic iterate sequence $x_k$ (`1` for even $k$, `1/2` for odd $k$) for `IsModifiedMann3`
under `(err3T, err3f, err3g, err3Alpha)`. -/
noncomputable def err3MannX : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2

/-- Unfolding identity for `err3MannX`. -/
lemma err3MannX_def : err3MannX = fun k : ℕ ↦ if Even k then (1 : ℝ) else 1 / 2 := by rfl

/-- Periodic output sequence $y_k$ (`1/2` for even $k$, `1` for odd $k$) for `IsModifiedMann3`
under `(err3T, err3f, err3g, err3Alpha)`. -/
noncomputable def err3MannY : ℕ → ℝ := fun k ↦ if Even k then 1 / 2 else 1

/-- Unfolding identity for `err3MannY`. -/
lemma err3MannY_def : err3MannY = fun k : ℕ ↦ if Even k then (1 / 2 : ℝ) else 1 := by rfl

/-- `err3MannX` starts at $x_0 = 1$. -/
theorem err3MannX_zero : err3MannX 0 = 1 := by
  simp [err3MannX_def]

/-- `(err3MannX, err3MannY)` satisfies the literal three-map modified Mann recurrence
`IsModifiedMann3 err3T err3f err3g err3Alpha`. -/
theorem isModifiedMann3_err3 :
    IsModifiedMann3 err3T err3f err3g err3Alpha err3MannX err3MannY := by
  rw [isModifiedMann3_iff]
  intro n
  have he0 : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have he2 : Even (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]
    exact even_two_mul (n + 1)
  simp only [err3MannX_def, err3MannY_def, he0, ho, he2, ↓reduceIte, err3f_apply, err3g_apply,
    err3Alpha_apply, err3T_apply, smul_eq_mul]
  norm_num

/-- At every even index, `err3MannY (2 * n) = 1 / 2`. -/
theorem err3MannY_even (n : ℕ) : err3MannY (2 * n) = 1 / 2 := by
  simp [err3MannY_def, even_two_mul n]

/-- At every odd index, `err3MannY (2 * n + 1) = 1`. -/
theorem err3MannY_odd (n : ℕ) : err3MannY (2 * n + 1) = 1 := by
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  simp [err3MannY_def, ho]

/-- The sequence `err3MannY` oscillates between $1/2$ and $1$, so it fails to converge in
$\mathbb{R}$. -/
theorem not_tendsto_err3MannY : ¬ ∃ l, Tendsto err3MannY atTop (𝓝 l) :=
  not_exists_tendsto_of_even_odd_eq (by norm_num) err3MannY_even err3MannY_odd

/-- Periodic primary sequence $x_k$ (`1` for even $k$, `1/2` for odd $k$) for
`IsModifiedIshikawa3` under `(err3T, err3f, err3g, err3Alpha, err3Beta)`. -/
noncomputable def err3IshX : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2

/-- Unfolding identity for `err3IshX`. -/
lemma err3IshX_def : err3IshX = fun k : ℕ ↦ if Even k then (1 : ℝ) else 1 / 2 := by rfl

/-- Periodic intermediate sequence $y_k$ (`1/2` for even $k$, `1` for odd $k$) for
`IsModifiedIshikawa3`. -/
noncomputable def err3IshY : ℕ → ℝ := fun k ↦ if Even k then 1 / 2 else 1

/-- Unfolding identity for `err3IshY`. -/
lemma err3IshY_def : err3IshY = fun k : ℕ ↦ if Even k then (1 / 2 : ℝ) else 1 := by rfl

/-- Periodic outer sequence $z_k$ (`1/2` for even $k$, `1` for odd $k$) for
`IsModifiedIshikawa3`. -/
noncomputable def err3IshZ : ℕ → ℝ := fun k ↦ if Even k then 1 / 2 else 1

/-- Unfolding identity for `err3IshZ`. -/
lemma err3IshZ_def : err3IshZ = fun k : ℕ ↦ if Even k then (1 / 2 : ℝ) else 1 := by rfl

/-- Periodic auxiliary preimage sequence $v_k$ (`1/2` for even $k$, `1` for odd $k$) for
`IsModifiedIshikawa3`. -/
noncomputable def err3IshV : ℕ → ℝ := fun k ↦ if Even k then 1 / 2 else 1

/-- Unfolding identity for `err3IshV`. -/
lemma err3IshV_def : err3IshV = fun k : ℕ ↦ if Even k then (1 / 2 : ℝ) else 1 := by rfl

/-- `err3IshX` starts at $x_0 = 1$. -/
theorem err3IshX_zero : err3IshX 0 = 1 := by
  simp [err3IshX_def]

/-- `(err3IshX, err3IshY, err3IshZ, err3IshV)` satisfies the literal three-map modified Ishikawa
recurrence `IsModifiedIshikawa3 err3T err3f err3g err3Alpha err3Beta`. -/
theorem isModifiedIshikawa3_err3 :
    IsModifiedIshikawa3 err3T err3f err3g err3Alpha err3Beta
      err3IshX err3IshY err3IshZ err3IshV := by
  rw [isModifiedIshikawa3_iff]
  intro n
  have he0 : Even (2 * n) := even_two_mul n
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have he2 : Even (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]
    exact even_two_mul (n + 1)
  simp only [err3IshX_def, err3IshY_def, err3IshZ_def, err3IshV_def, he0, ho, he2, ↓reduceIte,
    err3f_apply, err3g_apply, err3Alpha_apply, err3Beta_apply, err3T_apply, smul_eq_mul]
  norm_num

/-- At every even index, `err3IshZ (2 * n) = 1 / 2`. -/
theorem err3IshZ_even (n : ℕ) : err3IshZ (2 * n) = 1 / 2 := by
  simp [err3IshZ_def, even_two_mul n]

/-- At every odd index, `err3IshZ (2 * n + 1) = 1`. -/
theorem err3IshZ_odd (n : ℕ) : err3IshZ (2 * n + 1) = 1 := by
  have ho : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  simp [err3IshZ_def, ho]

/-- The Ishikawa sequence `err3IshZ` oscillates between $1/2$ and $1$, so it fails to converge in
$\mathbb{R}$. -/
theorem not_tendsto_err3IshZ : ¬ ∃ l, Tendsto err3IshZ atTop (𝓝 l) :=
  not_exists_tendsto_of_even_odd_eq (by norm_num) err3IshZ_even err3IshZ_odd

/-! #### Smooth polynomial counterexample $g(x) = x(x - 2)$ on $\mathbb{R}$ -/

/-- Smooth quadratic companion map $g(x) = x (x - 2)$ on $\mathbb{R}$. -/
def err3PolyG : ℝ → ℝ := fun x ↦ x * (x - 2)

/-- Unfolding identity for `err3PolyG`. -/
lemma err3PolyG_def : err3PolyG = fun x : ℝ ↦ x * (x - 2) := by rfl

/-- Evaluation formula for `err3PolyG x`. -/
@[simp, grind =]
lemma err3PolyG_apply (x : ℝ) : err3PolyG x = x * (x - 2) := by rfl

/-- `err3PolyG` is continuous on $\mathbb{R}$. -/
theorem continuous_err3PolyG : Continuous err3PolyG := by
  rw [err3PolyG_def]
  exact continuous_id.mul (continuous_id.sub continuous_const)

/-- `err3T` is `(err3f, err3PolyG)`-weakly contractive on $\mathbb{R}$. -/
theorem isFGWeaklyContractive_err3Poly : IsFGWeaklyContractive err3T err3f err3PolyG :=
  isFGWeaklyContractive_err3T err3f err3PolyG

/-- The pair `(err3T, err3PolyG)` is weakly compatible on $\mathbb{R}$. -/
theorem weaklyCompatible_err3T_err3PolyG : Function.WeaklyCompatible err3T err3PolyG := by
  rw [Function.weaklyCompatible_iff]
  intro x _
  simp [err3T_apply, err3PolyG_apply]

/-- The closure of `Set.range err3T` is contained in `Set.range err3PolyG`. -/
theorem closure_range_err3T_subset_err3PolyG : closure (range err3T) ⊆ range err3PolyG := by
  rw [closure_range_err3T_eq, singleton_subset_iff]
  exact ⟨0, by simp⟩

/-- `Set.range err3PolyG` equals $[-1, \infty)$ and is therefore convex over $\mathbb{R}$. -/
theorem convex_range_err3PolyG : Convex ℝ (range err3PolyG) := by
  have hrange : range err3PolyG = Ici (-1 : ℝ) := by
    ext y
    simp only [mem_range, err3PolyG_apply, mem_Ici]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨1 + Real.sqrt (y + 1), ?_⟩⟩
    · nlinarith [sq_nonneg (x - 1)]
    · have hsq : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
      nlinarith
  rw [hrange]
  exact convex_Ici (-1)

/-- Zero is the unique common fixed point of `err3T`, `err3f`, and `err3PolyG` on $\mathbb{R}$. -/
theorem err3Poly_unique_commonFixedPt :
    ∃! z : ℝ, err3T z = z ∧ err3f z = z ∧ err3PolyG z = z :=
  ⟨0, by simp, fun z ⟨hTz, _, _⟩ ↦ by simpa using hTz.symm⟩

/-- Recursive sequence of even-step iterates $x_{2n} \in [1, 2]$ starting at $x_0 = 2$ for the
smooth polynomial modified Mann counterexample. -/
noncomputable def err3PolyEvenX : ℕ → ℝ
  | 0 => 2
  | n + 1 => 1 + Real.sqrt (1 + err3PolyG (err3PolyEvenX n / 2) / 2)

/-- Initial value `err3PolyEvenX 0 = 2`. -/
@[simp, grind =]
lemma err3PolyEvenX_zero : err3PolyEvenX 0 = 2 := by rfl

/-- Step recurrence for `err3PolyEvenX (n + 1)`. -/
@[simp, grind =]
lemma err3PolyEvenX_succ (n : ℕ) :
    err3PolyEvenX (n + 1) = 1 + Real.sqrt (1 + err3PolyG (err3PolyEvenX n / 2) / 2) := by
  rfl

private lemma err3PolyEvenX_mem_Icc : ∀ n, err3PolyEvenX n ∈ Icc (1 : ℝ) 2
  | 0 => by
    rw [err3PolyEvenX_zero]
    constructor <;> norm_num
  | n + 1 => by
    obtain ⟨hu1, hu2⟩ := err3PolyEvenX_mem_Icc n
    set u : ℝ := err3PolyEvenX n
    set w : ℝ := err3PolyG (u / 2) / 2
    have hw_lo : -1 / 2 ≤ w := by
      simp only [w, err3PolyG_apply]
      nlinarith [sq_nonneg (u / 2 - 1)]
    have hw_hi : w ≤ -3 / 8 := by
      simp only [w, err3PolyG_apply]
      nlinarith
    rw [err3PolyEvenX_succ]
    change 1 + Real.sqrt (1 + w) ∈ Icc 1 2
    refine ⟨by linarith [Real.sqrt_nonneg (1 + w)], ?_⟩
    have hsqrt_le : Real.sqrt (1 + w) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith

/-- Iterate sequence $x_k$ starting at $x_0 = 2$ for the smooth polynomial modified Mann
counterexample under `(err3T, err3f, err3PolyG, err3Alpha)`. -/
noncomputable def err3PolyMannX : ℕ → ℝ :=
  fun k ↦ if k % 2 = 0 then err3PolyEvenX (k / 2) else err3PolyEvenX (k / 2) / 2

/-- Unfolding identity for `err3PolyMannX`. -/
lemma err3PolyMannX_def :
    err3PolyMannX =
      fun k : ℕ ↦ if k % 2 = 0 then err3PolyEvenX (k / 2) else err3PolyEvenX (k / 2) / 2 := by
  rfl

/-- Output sequence $y_k$ for the smooth polynomial modified Mann counterexample under
`(err3T, err3f, err3PolyG, err3Alpha)`. -/
noncomputable def err3PolyMannY : ℕ → ℝ :=
  fun k ↦ if k % 2 = 0 then err3PolyEvenX (k / 2) / 2
    else err3PolyG (err3PolyEvenX (k / 2) / 2) / 2

/-- Unfolding identity for `err3PolyMannY`. -/
lemma err3PolyMannY_def :
    err3PolyMannY =
      fun k : ℕ ↦ if k % 2 = 0 then err3PolyEvenX (k / 2) / 2
        else err3PolyG (err3PolyEvenX (k / 2) / 2) / 2 := by
  rfl

/-- `err3PolyMannX` starts at $x_0 = 2$. -/
theorem err3PolyMannX_zero : err3PolyMannX 0 = 2 := by
  simp [err3PolyMannX_def]

/-- `(err3PolyMannX, err3PolyMannY)` satisfies `IsModifiedMann3 err3T err3f err3PolyG err3Alpha`. -/
theorem isModifiedMann3_err3Poly :
    IsModifiedMann3 err3T err3f err3PolyG err3Alpha err3PolyMannX err3PolyMannY := by
  rw [isModifiedMann3_iff]
  intro n
  have hm0 : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have hd0 : (2 * n) / 2 = n := Nat.mul_div_right n (by decide : 0 < 2)
  have hm1 : (2 * n + 1) % 2 = 1 := by omega
  have hd1 : (2 * n + 1) / 2 = n := by omega
  have hm2 : (2 * n + 2) % 2 = 0 := by omega
  have hd2 : (2 * n + 2) / 2 = n + 1 := by omega
  simp only [err3PolyMannX_def, err3PolyMannY_def, hm0, hd0, hm1, hd1, hm2, hd2,
    Nat.one_ne_zero, ↓reduceIte, err3f_apply, err3Alpha_apply, err3T_apply, smul_eq_mul]
  obtain ⟨hu1, hu2⟩ := err3PolyEvenX_mem_Icc n
  set u : ℝ := err3PolyEvenX n
  set w : ℝ := err3PolyG (u / 2) / 2
  have hw_nn : 0 ≤ 1 + w := by
    simp only [w, err3PolyG_apply]
    nlinarith [sq_nonneg (u / 2 - 1)]
  refine ⟨trivial, by ring, ?_, by ring⟩
  change w = err3PolyG (1 + Real.sqrt (1 + w))
  rw [err3PolyG_apply]
  have hsq : Real.sqrt (1 + w) ^ 2 = 1 + w := Real.sq_sqrt hw_nn
  nlinarith

/-- Every even-indexed term `err3PolyMannY (2 * n)` belongs to $[1/2, 1]$. -/
theorem err3PolyMannY_even_mem (n : ℕ) : err3PolyMannY (2 * n) ∈ Icc (1 / 2 : ℝ) 1 := by
  have hm0 : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have hd0 : (2 * n) / 2 = n := Nat.mul_div_right n (by decide : 0 < 2)
  simp only [err3PolyMannY_def, hm0, hd0, ↓reduceIte, mem_Icc]
  obtain ⟨hu1, hu2⟩ := err3PolyEvenX_mem_Icc n
  constructor <;> linarith

/-- Every odd-indexed term `err3PolyMannY (2 * n + 1)` belongs to $[-1/2, -3/8]$. -/
theorem err3PolyMannY_odd_mem (n : ℕ) : err3PolyMannY (2 * n + 1) ∈ Icc (-1 / 2 : ℝ) (-3 / 8) := by
  have hm1 : (2 * n + 1) % 2 = 1 := by omega
  have hd1 : (2 * n + 1) / 2 = n := by omega
  simp only [err3PolyMannY_def, hm1, hd1, Nat.one_ne_zero, ↓reduceIte, err3PolyG_apply, mem_Icc]
  obtain ⟨hu1, hu2⟩ := err3PolyEvenX_mem_Icc n
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (err3PolyEvenX n / 2 - 1)]
  · nlinarith

/-- Because even terms lie in $[1/2, 1]$ while odd terms lie in $[-1/2, -3/8]$, `err3PolyMannY`
has no limit in $\mathbb{R}$. -/
theorem not_tendsto_err3PolyMannY : ¬ ∃ l, Tendsto err3PolyMannY atTop (𝓝 l) := by
  rintro ⟨l, hu⟩
  obtain ⟨hte, hto⟩ := tendsto_even_and_odd hu
  have hle : l ∈ Icc (1 / 2 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hte (Eventually.of_forall err3PolyMannY_even_mem)
  have hlo : l ∈ Icc (-1 / 2 : ℝ) (-3 / 8) :=
    isClosed_Icc.mem_of_tendsto hto (Eventually.of_forall err3PolyMannY_odd_mem)
  linarith [hle.1, hlo.2]

/-- Direct disproof of convergence for the literal three-map modified Mann recurrence: all stated
normed-space hypotheses hold for `(err3T, err3f, err3g, err3Alpha)` on $\mathbb{R}$, yet
`(err3MannY n)` fails to converge. -/
theorem disproof_literal_theorem26 :
    ∃ (T f g : ℝ → ℝ) (α : ℕ → ℝ) (x y : ℕ → ℝ),
      IsFGWeaklyContractive T f g ∧ Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧ closure (range T) ⊆ range f ∧
      closure (range T) ⊆ range g ∧ Convex ℝ (range f) ∧ Convex ℝ (range g) ∧
      IsComplete (closure (range T)) ∧ (∀ n, 0 ≤ α n ∧ α n ≤ 1) ∧ ¬ Summable α ∧
      IsModifiedMann3 T f g α x y ∧ ¬ ∃ l, Tendsto y atTop (𝓝 l) :=
  ⟨err3T, err3f, err3g, err3Alpha, err3MannX, err3MannY,
    isFGWeaklyContractive_err3, weaklyCompatible_err3T_err3f, weaklyCompatible_err3T_err3g,
    closure_range_err3T_subset_err3f, closure_range_err3T_subset_err3g,
    convex_range_err3f, convex_range_err3g, isComplete_closure_range_err3T,
    err3Alpha_mem_Icc, not_summable_err3Alpha, isModifiedMann3_err3, not_tendsto_err3MannY⟩

/-- Continuous/polynomial disproof of convergence for the literal three-map modified Mann
recurrence: even when $T$, $f$, and $g$ are all continuous (in fact polynomial) on $\mathbb{R}$, all
stated normed-space hypotheses hold for `(err3T, err3f, err3PolyG, err3Alpha)` while
`(err3PolyMannY n)` fails to converge. -/
theorem disproof_literal_theorem26_continuous :
    ∃ (T f g : ℝ → ℝ) (α : ℕ → ℝ) (x y : ℕ → ℝ),
      Continuous T ∧ Continuous f ∧ Continuous g ∧
      IsFGWeaklyContractive T f g ∧ Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧ closure (range T) ⊆ range f ∧
      closure (range T) ⊆ range g ∧ Convex ℝ (range f) ∧ Convex ℝ (range g) ∧
      IsComplete (closure (range T)) ∧ (∀ n, 0 ≤ α n ∧ α n ≤ 1) ∧ ¬ Summable α ∧
      IsModifiedMann3 T f g α x y ∧ ¬ ∃ l, Tendsto y atTop (𝓝 l) :=
  ⟨err3T, err3f, err3PolyG, err3Alpha, err3PolyMannX, err3PolyMannY,
    by rw [err3T_def]; exact continuous_const,
    by rw [err3f_def]; exact continuous_id,
    continuous_err3PolyG,
    isFGWeaklyContractive_err3Poly, weaklyCompatible_err3T_err3f,
    weaklyCompatible_err3T_err3PolyG, closure_range_err3T_subset_err3f,
    closure_range_err3T_subset_err3PolyG, convex_range_err3f, convex_range_err3PolyG,
    isComplete_closure_range_err3T, err3Alpha_mem_Icc,
    not_summable_err3Alpha, isModifiedMann3_err3Poly, not_tendsto_err3PolyMannY⟩

/-- Direct disproof of convergence for the literal three-map modified Ishikawa recurrence: all
stated normed-space hypotheses hold for `(err3T, err3f, err3g, err3Alpha, err3Beta)` on
$\mathbb{R}$, yet `(err3IshZ n)` fails to converge. -/
theorem disproof_literal_theorem27 :
    ∃ (T f g : ℝ → ℝ) (α β : ℕ → ℝ) (x y z v : ℕ → ℝ),
      IsFGWeaklyContractive T f g ∧ Function.WeaklyCompatible T f ∧
      Function.WeaklyCompatible T g ∧ closure (range T) ⊆ range f ∧
      closure (range T) ⊆ range g ∧ Convex ℝ (range f) ∧ Convex ℝ (range g) ∧
      IsComplete (closure (range T)) ∧ (∀ n, 0 ≤ α n ∧ α n ≤ 1) ∧
      (∀ n, 0 ≤ β n ∧ β n ≤ 1) ∧ ¬ Summable (fun n ↦ α n * β n) ∧
      IsModifiedIshikawa3 T f g α β x y z v ∧ ¬ ∃ l, Tendsto z atTop (𝓝 l) :=
  ⟨err3T, err3f, err3g, err3Alpha, err3Beta, err3IshX, err3IshY, err3IshZ, err3IshV,
    isFGWeaklyContractive_err3, weaklyCompatible_err3T_err3f, weaklyCompatible_err3T_err3g,
    closure_range_err3T_subset_err3f, closure_range_err3T_subset_err3g,
    convex_range_err3f, convex_range_err3g, isComplete_closure_range_err3T,
    err3Alpha_mem_Icc, err3Beta_mem_Icc, not_summable_mul_err3Alpha_err3Beta,
    isModifiedIshikawa3_err3, not_tendsto_err3IshZ⟩

end Discrepancy3

end Papers.arxiv_2510_16268
