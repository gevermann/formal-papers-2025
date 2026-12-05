module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Braun and Filipe Fernandes,
   "Bifurcations of polynomial functions with diffeomorphic fibers", arXiv:2508.01104
   (2025-08-01), https://arxiv.org/abs/2508.01104. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Polynomial.Basic

/-!
# Admissible Bifurcation Polynomials

Real polynomials `p : ℝ[X]` satisfying the admissibility hypotheses of Braun and Fernandes
(`arXiv:2508.01104v1`, Section 2): a positive local minimum `xm > 0` and positive local
maximum `xM > 0`, both at level `0`, with a unique third real root `xb` strictly between `xm` and
`xM`. Both relative orders `xm < xM` and `xM < xm` are supported symmetrically, and nonvanishing
of `p.derivative` at `xb` is not assumed.

## Main declarations

- `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly`: admissibility predicate on
  `(p, xm, xb, xM)` together with basic structural properties (`ne_zero`, `xm_ne_xM`, `xm_ne_xb`,
  `xb_ne_xM`, `xb_pos`, `eval_zero_ne_zero`, `derivative_eval_xm`, `derivative_eval_xM`,
  `three_le_natDegree`, `derivative_ne_zero`).
- `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_local_extrema_neighborhoods`:
  disjoint positive neighborhoods of `xm`, `xb`, `xM` with strict piecewise monotonicity,
  nonvanishing derivative off `{xm, xb, xM}`, and a uniform lower bound `ε ≤ |p.eval x|` outside
  the union of the three neighborhoods.
- `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_eps_three_roots`:
  for every `c ∈ (-ε, ε)`, `p.eval x + c = 0` has exactly three positive real roots `x₁ < x₂ < x₃`,
  and when `c ≠ 0` all three roots have nonzero derivative.
- `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xm_pos_neighborhood`,
  `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xM_neg_neighborhood`,
  `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xm_splitting`,
  `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xM_splitting`,
  `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xm_vanishing`,
  `Papers.arxiv_2508_01104.IsAdmissibleBifurcationPoly.exists_xM_vanishing`:
  local sign, splitting, and vanishing witnesses near `xm` and `xM`.
- `Papers.arxiv_2508_01104.concretePoly`,
  `Papers.arxiv_2508_01104.isAdmissibleBifurcationPoly_concretePoly`,
  `Papers.arxiv_2508_01104.derivative_eval_two_concretePoly`:
  the explicit admissible polynomial `(X - 3)^2 * (X - 2) * (X - 1)^2`.
- `Papers.arxiv_2508_01104.erratumPoly`,
  `Papers.arxiv_2508_01104.isAdmissibleBifurcationPoly_erratumPoly`,
  `Papers.arxiv_2508_01104.derivative_eval_two_erratumPoly`,
  `Papers.arxiv_2508_01104.transversal_graph_iff_derivative_ne_zero`,
  `Papers.arxiv_2508_01104.not_transversal_graph_erratumPoly`,
  `Papers.arxiv_2508_01104.not_forall_admissible_transversal_graph`:
  counterexample and explicit refutation showing that admissibility alone does not imply
  transversality at `xb`, and exact characterization of transversality of the graph of `p` to the
  `x`-axis via `p.derivative.eval xb ≠ 0`.

## Source correspondence

- `Example_Arxiv.tex` (`arXiv:2508.01104v1`), Section 2:
  - Line 104: `IsAdmissibleBifurcationPoly`.
  - Line 105: `IsAdmissibleBifurcationPoly.eval_zero_ne_zero`,
    `transversal_graph_iff_derivative_ne_zero`, `not_forall_admissible_transversal_graph`.
  - Lines 106–110: `concretePoly`, `isAdmissibleBifurcationPoly_concretePoly`,
    `derivative_eval_two_concretePoly`.
  - Lines 118–126: `IsAdmissibleBifurcationPoly.exists_local_extrema_neighborhoods`,
    `IsAdmissibleBifurcationPoly.exists_eps_three_roots`.
  - Line 127: `IsAdmissibleBifurcationPoly.derivative_eval_xm`,
    `IsAdmissibleBifurcationPoly.derivative_eval_xM`, and the `c ≠ 0` nonvanishing-derivative
    clause of `IsAdmissibleBifurcationPoly.exists_eps_three_roots`.
-/

public section

namespace Papers.arxiv_2508_01104

open Polynomial Set Filter Topology

/-! ### Admissible bifurcation polynomials -/

/-- An admissible polynomial `p : ℝ[X]` with positive local minimum `xm` at level `0`, positive
local maximum `xM` at level `0`, unique intermediate root `xb` strictly between `xm` and `xM`,
and no other real roots. -/
structure IsAdmissibleBifurcationPoly (p : Polynomial ℝ) (xm xb xM : ℝ) : Prop where
  /-- The local minimum `xm` is strictly positive. -/
  xm_pos : 0 < xm
  /-- The local maximum `xM` is strictly positive. -/
  xM_pos : 0 < xM
  /-- `p.eval` attains a local minimum at `xm`. -/
  isLocalMin_xm : IsLocalMin (fun x ↦ p.eval x) xm
  /-- `p` vanishes at `xm`. -/
  eval_xm : p.eval xm = 0
  /-- `p.eval` attains a local maximum at `xM`. -/
  isLocalMax_xM : IsLocalMax (fun x ↦ p.eval x) xM
  /-- `p` vanishes at `xM`. -/
  eval_xM : p.eval xM = 0
  /-- The third root `xb` lies strictly between `xm` and `xM`. -/
  xb_between : xb ∈ Set.Ioo (min xm xM) (max xm xM)
  /-- `p` vanishes at `xb`. -/
  eval_xb : p.eval xb = 0
  /-- `p` does not vanish outside `{xm, xb, xM}`. -/
  eval_ne_zero_of_notMem : ∀ c, c ∉ ({xm, xb, xM} : Set ℝ) → p.eval c ≠ 0

namespace IsAdmissibleBifurcationPoly

variable {p : Polynomial ℝ} {xm xb xM : ℝ}

/-- The local extremum points `xm` and `xM` are distinct. -/
theorem xm_ne_xM (hp : IsAdmissibleBifurcationPoly p xm xb xM) : xm ≠ xM := by
  intro h
  have h1 := hp.xb_between.1
  have h2 := hp.xb_between.2
  rw [h, min_self] at h1
  rw [h, max_self] at h2
  exact lt_asymm h1 h2

/-- The local minimum `xm` is distinct from the intermediate root `xb`. -/
theorem xm_ne_xb (hp : IsAdmissibleBifurcationPoly p xm xb xM) : xm ≠ xb := by
  intro h
  have h1 := hp.xb_between.1
  have h2 := hp.xb_between.2
  rw [← h] at h1 h2
  rcases min_cases xm xM with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at h1; exact lt_irrefl xm h1
  · have hmax : max xm xM = xm := max_eq_left (le_of_lt (by linarith [hmin]))
    rw [hmax] at h2; exact lt_irrefl xm h2

/-- The intermediate root `xb` is distinct from the local maximum `xM`. -/
theorem xb_ne_xM (hp : IsAdmissibleBifurcationPoly p xm xb xM) : xb ≠ xM := by
  intro h
  have h1 := hp.xb_between.1
  have h2 := hp.xb_between.2
  rw [h] at h1 h2
  rcases min_cases xm xM with ⟨_, hle⟩ | ⟨hmin, _⟩
  · have hmax : max xm xM = xM := max_eq_right hle
    rw [hmax] at h2; exact lt_irrefl xM h2
  · rw [hmin] at h1; exact lt_irrefl xM h1

/-- The intermediate root `xb` is strictly positive. -/
theorem xb_pos (hp : IsAdmissibleBifurcationPoly p xm xb xM) : 0 < xb :=
  lt_trans (lt_min hp.xm_pos hp.xM_pos) hp.xb_between.1

/-- An admissible polynomial does not vanish at `0`. -/
theorem eval_zero_ne_zero (hp : IsAdmissibleBifurcationPoly p xm xb xM) : p.eval 0 ≠ 0 := by
  apply hp.eval_ne_zero_of_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨hp.xm_pos.ne, hp.xb_pos.ne, hp.xM_pos.ne⟩

/-- An admissible polynomial is nonzero. -/
theorem ne_zero (hp : IsAdmissibleBifurcationPoly p xm xb xM) : p ≠ 0 :=
  fun h ↦ hp.eval_zero_ne_zero (by simp [h])

/-- The derivative of an admissible polynomial vanishes at `xm`. -/
theorem derivative_eval_xm (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    p.derivative.eval xm = 0 :=
  hp.isLocalMin_xm.hasDerivAt_eq_zero (p.hasDerivAt xm)

/-- The derivative of an admissible polynomial vanishes at `xM`. -/
theorem derivative_eval_xM (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    p.derivative.eval xM = 0 :=
  hp.isLocalMax_xM.hasDerivAt_eq_zero (p.hasDerivAt xM)

/-- An admissible polynomial has degree at least `3`. -/
theorem three_le_natDegree (hp : IsAdmissibleBifurcationPoly p xm xb xM) : 3 ≤ p.natDegree := by
  classical
  let S : Finset ℝ := {xm, xb, xM}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hp.xb_ne_xM]
    simp [hp.xm_ne_xb, hp.xm_ne_xM]
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp.ne_zero, IsRoot]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp.eval_xm
    · exact hp.eval_xb
    · exact hp.eval_xM
  calc
    3 = S.card := hS_card.symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := card_roots' p

/-- The derivative of an admissible polynomial is nonzero. -/
theorem derivative_ne_zero (hp : IsAdmissibleBifurcationPoly p xm xb xM) : p.derivative ≠ 0 := by
  intro h
  have hC : p = C (p.coeff 0) := eq_C_of_derivative_eq_zero h
  have hdeg : p.natDegree = 0 := by rw [hC, natDegree_C]
  linarith [hp.three_le_natDegree]

/-! ### Helper lemmas for local monotonicity and root isolation -/

private lemma exists_pos_forall_mem_ne_dist_le (T : Finset ℝ) (a : ℝ) :
    ∃ δ > 0, ∀ d ∈ T, d ≠ a → δ ≤ |a - d| := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hd ↦ False.elim (Finset.notMem_empty _ hd)⟩
  | @insert b s _ ih =>
    obtain ⟨δ, hδ, hs⟩ := ih
    by_cases hba : b = a
    · refine ⟨δ, hδ, fun d hd hda ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact (hda hba).elim
      · exact hs d hds hda
    · refine ⟨min δ |a - b|, lt_min hδ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hba))),
        fun d hd hda ↦ ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hds
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs d hds hda)

private lemma eval_pos_of_mem_Ioo_of_ne_zero {q : Polynomial ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hq0 : 0 < q.eval x₀)
    (hne : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0) :
    ∀ x ∈ Set.Ioo a b, 0 < q.eval x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hlt : q.eval x < 0 := lt_of_le_of_ne hle (hne x hx)
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hxx₀
      (q.differentiable.continuous.continuousOn) ⟨hlt.le, hq0.le⟩
    exact hne z ⟨hx.1.trans_le hz.1, hz.2.trans_lt hx₀.2⟩ hz0
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx₀x
      (q.differentiable.continuous.continuousOn) ⟨hlt.le, hq0.le⟩
    exact hne z ⟨hx₀.1.trans_le hz.1, hz.2.trans_lt hx.2⟩ hz0

private lemma eval_neg_of_mem_Ioo_of_ne_zero {q : Polynomial ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hq0 : q.eval x₀ < 0)
    (hne : ∀ x ∈ Set.Ioo a b, q.eval x ≠ 0) :
    ∀ x ∈ Set.Ioo a b, q.eval x < 0 := by
  have h := eval_pos_of_mem_Ioo_of_ne_zero (q := -q) hx₀ (by simpa using hq0)
    (fun x hx ↦ by simpa using hne x hx)
  intro x hx
  simpa using h x hx

private lemma strictMonoOn_Icc_and_deriv_pos_of_lt {q : Polynomial ℝ} {a b : ℝ}
    (hab : a < b) (hlt : q.eval a < q.eval b)
    (hd : ∀ x ∈ Set.Ioo a b, q.derivative.eval x ≠ 0) :
    StrictMonoOn q.eval (Set.Icc a b) ∧ ∀ x ∈ Set.Ioo a b, 0 < q.derivative.eval x := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun x ↦ q.eval x) hab
    q.differentiable.continuous.continuousOn q.differentiable.differentiableOn
  rw [q.deriv] at hslope
  have hc_pos : 0 < q.derivative.eval c := by
    rw [hslope]
    exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr hab)
  have hd_pos : ∀ x ∈ Set.Ioo a b, 0 < q.derivative.eval x :=
    eval_pos_of_mem_Ioo_of_ne_zero hc hc_pos hd
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc a b)
    q.differentiable.continuous.continuousOn ?_, hd_pos⟩
  intro x hx
  rw [interior_Icc] at hx
  rw [q.deriv]
  exact hd_pos x hx

private lemma strictAntiOn_Icc_and_deriv_neg_of_lt {q : Polynomial ℝ} {a b : ℝ}
    (hab : a < b) (hlt : q.eval b < q.eval a)
    (hd : ∀ x ∈ Set.Ioo a b, q.derivative.eval x ≠ 0) :
    StrictAntiOn q.eval (Set.Icc a b) ∧ ∀ x ∈ Set.Ioo a b, q.derivative.eval x < 0 := by
  have h := strictMonoOn_Icc_and_deriv_pos_of_lt (q := -q) hab (by simpa using hlt)
    (fun x hx ↦ by simpa using hd x hx)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · simpa using h.1 hx hy hxy
  · simpa using h.2 x hx

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : StrictMonoOn f (Set.Icc a b)) (h₂ : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact h₁ ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact h₂ ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact lt_trans (h₁ ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb)
        (h₂ ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby)

private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : StrictAntiOn f (Set.Icc a b)) (h₂ : StrictAntiOn f (Set.Icc b c)) :
    StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact h₁ ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact h₂ ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact lt_trans (h₂ ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby)
        (h₁ ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb)

private lemma existsUnique_Ioo_of_strictMonoOn {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b))
    (ha : f a < y) (hb : y < f b) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = y := by
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf ⟨ha.le, hb.le⟩
  have hxa : x ≠ a := fun h ↦ by rw [h] at hfx; exact ha.ne hfx
  have hxb : x ≠ b := fun h ↦ by rw [h] at hfx; exact hb.ne' hfx
  refine ⟨x, ⟨⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩, hfx⟩, ?_⟩
  rintro z ⟨hz, hfz⟩
  exact hmono.injOn (Ioo_subset_Icc_self hz) hx (hfz.trans hfx.symm)

private lemma existsUnique_Ioo_of_strictAntiOn {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hanti : StrictAntiOn f (Set.Icc a b))
    (hb : f b < y) (ha : y < f a) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = y := by
  have h := existsUnique_Ioo_of_strictMonoOn (f := -f) (y := -y) hab hf.neg
    (fun x hx z hz hxz ↦ neg_lt_neg (hanti hx hz hxz)) (by simpa using ha) (by simpa using hb)
  simpa [neg_eq_iff_eq_neg] using h

private lemma exists_two_roots_Ioo_of_anti_mono {q : Polynomial ℝ} {a r ε c : ℝ}
    (hr : 0 < r) (hq_a : q.eval a = 0)
    (h_sub : ε ≤ q.eval (a - r)) (h_add : ε ≤ q.eval (a + r))
    (h_anti : StrictAntiOn q.eval (Set.Icc (a - r) a))
    (h_mono : StrictMonoOn q.eval (Set.Icc a (a + r)))
    (hd : ∀ x ∈ Set.Ioo (a - r) (a + r) \ {a}, q.derivative.eval x ≠ 0)
    (hc : c ∈ Set.Ioo (-ε) 0) :
    ∃ u₁ ∈ Set.Ioo (a - r) a, ∃ u₂ ∈ Set.Ioo a (a + r),
      q.eval u₁ + c = 0 ∧ q.eval u₂ + c = 0 ∧
      q.derivative.eval u₁ ≠ 0 ∧ q.derivative.eval u₂ ≠ 0 ∧
      ∀ x ∈ Set.Ioo (a - r) (a + r), q.eval x + c = 0 ↔ x = u₁ ∨ x = u₂ := by
  obtain ⟨u₁, ⟨hu₁_mem, hu₁_val⟩, hu₁_u⟩ := existsUnique_Ioo_of_strictAntiOn
    (f := q.eval) (y := -c) (by linarith) q.differentiable.continuous.continuousOn h_anti
    (by linarith [hq_a, hc.2]) (by linarith [hc.1])
  obtain ⟨u₂, ⟨hu₂_mem, hu₂_val⟩, hu₂_u⟩ := existsUnique_Ioo_of_strictMonoOn
    (f := q.eval) (y := -c) (by linarith) q.differentiable.continuous.continuousOn h_mono
    (by linarith [hq_a, hc.2]) (by linarith [hc.1])
  have hu₁_I : u₁ ∈ Set.Ioo (a - r) (a + r) := ⟨hu₁_mem.1, hu₁_mem.2.trans (by linarith)⟩
  have hu₂_I : u₂ ∈ Set.Ioo (a - r) (a + r) :=
    ⟨(by linarith : a - r < a).trans hu₂_mem.1, hu₂_mem.2⟩
  refine ⟨u₁, hu₁_mem, u₂, hu₂_mem, by linarith, by linarith,
    hd u₁ ⟨hu₁_I, hu₁_mem.2.ne⟩, hd u₂ ⟨hu₂_I, hu₂_mem.1.ne'⟩, fun x hx ↦ ?_⟩
  refine ⟨fun hxc ↦ ?_, ?_⟩
  · rcases lt_trichotomy x a with hlt | rfl | hgt
    · exact Or.inl (hu₁_u x ⟨⟨hx.1, hlt⟩, by linarith⟩)
    · linarith [hq_a, hc.2]
    · exact Or.inr (hu₂_u x ⟨⟨hgt, hx.2⟩, by linarith⟩)
  · rintro (rfl | rfl) <;> linarith

private lemma exists_two_roots_Ioo_of_mono_anti {q : Polynomial ℝ} {a r ε c : ℝ}
    (hr : 0 < r) (hq_a : q.eval a = 0)
    (h_sub : q.eval (a - r) ≤ -ε) (h_add : q.eval (a + r) ≤ -ε)
    (h_mono : StrictMonoOn q.eval (Set.Icc (a - r) a))
    (h_anti : StrictAntiOn q.eval (Set.Icc a (a + r)))
    (hd : ∀ x ∈ Set.Ioo (a - r) (a + r) \ {a}, q.derivative.eval x ≠ 0)
    (hc : c ∈ Set.Ioo 0 ε) :
    ∃ v₁ ∈ Set.Ioo (a - r) a, ∃ v₂ ∈ Set.Ioo a (a + r),
      q.eval v₁ + c = 0 ∧ q.eval v₂ + c = 0 ∧
      q.derivative.eval v₁ ≠ 0 ∧ q.derivative.eval v₂ ≠ 0 ∧
      ∀ x ∈ Set.Ioo (a - r) (a + r), q.eval x + c = 0 ↔ x = v₁ ∨ x = v₂ := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁_eq, hv₂_eq, hd₁, hd₂, hiff⟩ :=
    exists_two_roots_Ioo_of_anti_mono (q := -q) (a := a) (r := r) (ε := ε) (c := -c)
      hr (by simpa using hq_a) (by rw [eval_neg]; linarith) (by rw [eval_neg]; linarith)
      (fun x hx y hy hxy ↦ by simpa using h_mono hx hy hxy)
      (fun x hx y hy hxy ↦ by simpa using h_anti hx hy hxy)
      (fun x hx ↦ by simpa using hd x hx) ⟨by linarith [hc.2], by linarith [hc.1]⟩
  rw [eval_neg] at hv₁_eq hv₂_eq
  refine ⟨v₁, hv₁, v₂, hv₂, by linarith, by linarith,
    by simpa using hd₁, by simpa using hd₂, fun x hx ↦ ?_⟩
  have hxiff := hiff x hx
  rw [eval_neg] at hxiff
  constructor <;> intro h
  · exact hxiff.mp (by linarith)
  · linarith [hxiff.mpr h]

/-! ### Local neighborhoods, monotonicity, and exact 3-roots theorem -/

/-- Around `xm`, `xb`, and `xM`, an admissible polynomial admits a common radius `r > 0` and
level threshold `ε > 0` (`ε ≤ |p.eval 0|`) such that the three `r`-intervals are pairwise disjoint
and positive, `p.eval` has the expected signs, piecewise strict monotonicity, and nonzero
derivative on the punctured intervals, and `ε ≤ |p.eval x|` outside their union. -/
theorem exists_local_extrema_neighborhoods (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∃ ε > 0,
      ε ≤ |p.eval 0| ∧
      Disjoint (Set.Ioo (xm - r) (xm + r)) (Set.Ioo (xb - r) (xb + r)) ∧
      Disjoint (Set.Ioo (xm - r) (xm + r)) (Set.Ioo (xM - r) (xM + r)) ∧
      Disjoint (Set.Ioo (xb - r) (xb + r)) (Set.Ioo (xM - r) (xM + r)) ∧
      Set.Ioo (xm - r) (xm + r) ⊆ Set.Ioi 0 ∧
      Set.Ioo (xb - r) (xb + r) ⊆ Set.Ioi 0 ∧
      Set.Ioo (xM - r) (xM + r) ⊆ Set.Ioi 0 ∧
      (∀ x ∈ Set.Ioo (xm - r) (xm + r), 0 ≤ p.eval x ∧ (p.eval x = 0 ↔ x = xm)) ∧
      ε ≤ p.eval (xm - r) ∧ ε ≤ p.eval (xm + r) ∧
      StrictAntiOn p.eval (Set.Icc (xm - r) xm) ∧
      StrictMonoOn p.eval (Set.Icc xm (xm + r)) ∧
      (∀ x ∈ Set.Ioo (xm - r) (xm + r) \ {xm}, p.derivative.eval x ≠ 0) ∧
      (∀ x ∈ Set.Ioo (xM - r) (xM + r), p.eval x ≤ 0 ∧ (p.eval x = 0 ↔ x = xM)) ∧
      p.eval (xM - r) ≤ -ε ∧ p.eval (xM + r) ≤ -ε ∧
      StrictMonoOn p.eval (Set.Icc (xM - r) xM) ∧
      StrictAntiOn p.eval (Set.Icc xM (xM + r)) ∧
      (∀ x ∈ Set.Ioo (xM - r) (xM + r) \ {xM}, p.derivative.eval x ≠ 0) ∧
      ((StrictMonoOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          p.eval (xb - r) ≤ -ε ∧ ε ≤ p.eval (xb + r)) ∨
        (StrictAntiOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          ε ≤ p.eval (xb - r) ∧ p.eval (xb + r) ≤ -ε)) ∧
      (∀ x ∈ Set.Ioo (xb - r) (xb + r) \ {xb}, p.derivative.eval x ≠ 0) ∧
      (∀ x : ℝ, x ∉ Set.Ioo (xm - r) (xm + r) → x ∉ Set.Ioo (xb - r) (xb + r) →
        x ∉ Set.Ioo (xM - r) (xM + r) → ε ≤ |p.eval x|) := by
  classical
  -- Unpack local extremum neighborhoods around `xm` and `xM`.
  obtain ⟨δm, hδm, hmin⟩ := Metric.eventually_nhds_iff.mp hp.isLocalMin_xm
  obtain ⟨δM, hδM, hmax⟩ := Metric.eventually_nhds_iff.mp hp.isLocalMax_xM
  -- Avoid all roots of `p.derivative` away from `{xm, xb, xM}`.
  let D : Finset ℝ := p.derivative.roots.toFinset
  obtain ⟨rm, hrm, hDm⟩ := exists_pos_forall_mem_ne_dist_le D xm
  obtain ⟨rb, hrb, hDb⟩ := exists_pos_forall_mem_ne_dist_le D xb
  obtain ⟨rM, hrM, hDM⟩ := exists_pos_forall_mem_ne_dist_le D xM
  -- Choose `r > 0` smaller than all positivity, separation, extremum, and derivative-root gaps.
  let r₀ := min (min xm (min xb xM))
    (min (min (|xm - xb| / 2) (|xm - xM| / 2)) (|xb - xM| / 2))
  let r₁ := min (min δm δM) (min rm (min rb rM))
  have hr₀ : 0 < r₀ := by
    refine lt_min (lt_min hp.xm_pos (lt_min hp.xb_pos hp.xM_pos)) ?_
    refine lt_min (lt_min ?_ ?_) ?_ <;>
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (by
        first | exact hp.xm_ne_xb | exact hp.xm_ne_xM | exact hp.xb_ne_xM)))
  have hr₁ : 0 < r₁ := lt_min (lt_min hδm hδM) (lt_min hrm (lt_min hrb hrM))
  let r := min r₀ r₁ / 2
  have hr : 0 < r := half_pos (lt_min hr₀ hr₁)
  have hr_lt_r₀ : r < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
  have hr_lt_r₁ : r < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
  -- Extract bounds from `r < r₀` and `r < r₁`.
  have hxm_r : 0 < xm - r := by
    have : r < xm := hr_lt_r₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hxb_r : 0 < xb - r := by
    have : r < xb := hr_lt_r₀.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hxM_r : 0 < xM - r := by
    have : r < xM := hr_lt_r₀.trans_le
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have h2r_mb : 2 * r < |xm - xb| := by
    have : r < |xm - xb| / 2 := hr_lt_r₀.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have h2r_mM : 2 * r < |xm - xM| := by
    have : r < |xm - xM| / 2 := hr_lt_r₀.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have h2r_bM : 2 * r < |xb - xM| := by
    have : r < |xb - xM| / 2 := hr_lt_r₀.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hr_δm : r < δm := hr_lt_r₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr_δM : r < δM := hr_lt_r₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr_rm : r < rm := hr_lt_r₁.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_rb : r < rb := hr_lt_r₁.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_rM : r < rM := hr_lt_r₁.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Disjointness of closed intervals `Icc (a - r) (a + r)` implies disjointness of `Ioo`.
  have hdisj_Icc {a b : ℝ} (h2r : 2 * r < |a - b|) :
      Disjoint (Set.Icc (a - r) (a + r)) (Set.Icc (b - r) (b + r)) := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hxa' : |a - x| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    have hxb' : |x - b| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hxb.2], by linarith [hxb.1]⟩
    have htri : |a - b| ≤ |a - x| + |x - b| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a - x) (x - b)
    linarith
  have hdisj_mb_Icc := hdisj_Icc h2r_mb
  have hdisj_mM_Icc := hdisj_Icc h2r_mM
  have hdisj_bM_Icc := hdisj_Icc h2r_bM
  have hdisj_mb : Disjoint (Set.Ioo (xm - r) (xm + r)) (Set.Ioo (xb - r) (xb + r)) :=
    hdisj_mb_Icc.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hdisj_mM : Disjoint (Set.Ioo (xm - r) (xm + r)) (Set.Ioo (xM - r) (xM + r)) :=
    hdisj_mM_Icc.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hdisj_bM : Disjoint (Set.Ioo (xb - r) (xb + r)) (Set.Ioo (xM - r) (xM + r)) :=
    hdisj_bM_Icc.mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  -- Derivative nonvanishing on punctured closed intervals `Icc (a - r) (a + r) \ {a}`.
  have hderiv_ne {a r_a : ℝ} (hr_a : r < r_a) (hDa : ∀ d ∈ D, d ≠ a → r_a ≤ |a - d|) :
      ∀ x ∈ Set.Icc (a - r) (a + r), x ≠ a → p.derivative.eval x ≠ 0 := by
    intro x hx hxa hx0
    have hxD : x ∈ D := (Multiset.mem_toFinset).mpr
      ((mem_roots hp.derivative_ne_zero).mpr hx0)
    have hle : r_a ≤ |a - x| := hDa x hxD hxa
    have hlt : |a - x| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  have hd_xm := hderiv_ne hr_rm hDm
  have hd_xb := hderiv_ne hr_rb hDb
  have hd_xM := hderiv_ne hr_rM hDM
  -- Sign and unique zero on `Icc (xm - r) (xm + r)` and `Icc (xM - r) (xM + r)`.
  have hxm_Icc : ∀ x ∈ Set.Icc (xm - r) (xm + r),
      0 ≤ p.eval x ∧ (p.eval x = 0 ↔ x = xm) := by
    intro x hx
    have hdist : dist x xm < δm := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hr_δm]
    have hnonneg : 0 ≤ p.eval x := by simpa [hp.eval_xm] using hmin hdist
    refine ⟨hnonneg, ⟨fun hx0 ↦ ?_, fun h ↦ by rw [h, hp.eval_xm]⟩⟩
    by_contra hne
    apply hp.eval_ne_zero_of_notMem x _ hx0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨hne, ?_, ?_⟩
    · intro hxb
      exact Set.disjoint_left.mp hdisj_mb_Icc hx (hxb ▸ ⟨by linarith, by linarith⟩)
    · intro hxM
      exact Set.disjoint_left.mp hdisj_mM_Icc hx (hxM ▸ ⟨by linarith, by linarith⟩)
  have hxM_Icc : ∀ x ∈ Set.Icc (xM - r) (xM + r),
      p.eval x ≤ 0 ∧ (p.eval x = 0 ↔ x = xM) := by
    intro x hx
    have hdist : dist x xM < δM := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hr_δM]
    have hnonpos : p.eval x ≤ 0 := by simpa [hp.eval_xM] using hmax hdist
    refine ⟨hnonpos, ⟨fun hx0 ↦ ?_, fun h ↦ by rw [h, hp.eval_xM]⟩⟩
    by_contra hne
    apply hp.eval_ne_zero_of_notMem x _ hx0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, hne⟩
    · intro hxm
      exact Set.disjoint_right.mp hdisj_mM_Icc hx (hxm ▸ ⟨by linarith, by linarith⟩)
    · intro hxb
      exact Set.disjoint_right.mp hdisj_bM_Icc hx (hxb ▸ ⟨by linarith, by linarith⟩)
  -- Strict positivity at `xm ± r` and strict negativity at `xM ± r`.
  have hxm_sub_pos : 0 < p.eval (xm - r) := by
    have h := hxm_Icc (xm - r) ⟨le_rfl, by linarith⟩
    exact lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp (by linarith)))
  have hxm_add_pos : 0 < p.eval (xm + r) := by
    have h := hxm_Icc (xm + r) ⟨by linarith, le_rfl⟩
    exact lt_of_le_of_ne h.1 (Ne.symm (mt h.2.mp (by linarith)))
  have hxM_sub_neg : p.eval (xM - r) < 0 := by
    have h := hxM_Icc (xM - r) ⟨le_rfl, by linarith⟩
    exact lt_of_le_of_ne h.1 (mt h.2.mp (by linarith))
  have hxM_add_neg : p.eval (xM + r) < 0 := by
    have h := hxM_Icc (xM + r) ⟨by linarith, le_rfl⟩
    exact lt_of_le_of_ne h.1 (mt h.2.mp (by linarith))
  -- Piecewise monotonicity around `xm` and `xM`.
  have hxm_left := strictAntiOn_Icc_and_deriv_neg_of_lt (q := p) (a := xm - r) (b := xm)
    (by linarith) (by simpa [hp.eval_xm] using hxm_sub_pos)
    (fun x hx ↦ hd_xm x ⟨hx.1.le, hx.2.le.trans (by linarith)⟩ hx.2.ne)
  have hxm_right := strictMonoOn_Icc_and_deriv_pos_of_lt (q := p) (a := xm) (b := xm + r)
    (by linarith) (by simpa [hp.eval_xm] using hxm_add_pos)
    (fun x hx ↦ hd_xm x ⟨(by linarith : xm - r ≤ xm).trans hx.1.le, hx.2.le⟩ hx.1.ne')
  have hxM_left := strictMonoOn_Icc_and_deriv_pos_of_lt (q := p) (a := xM - r) (b := xM)
    (by linarith) (by simpa [hp.eval_xM] using hxM_sub_neg)
    (fun x hx ↦ hd_xM x ⟨hx.1.le, hx.2.le.trans (by linarith)⟩ hx.2.ne)
  have hxM_right := strictAntiOn_Icc_and_deriv_neg_of_lt (q := p) (a := xM) (b := xM + r)
    (by linarith) (by simpa [hp.eval_xM] using hxM_add_neg)
    (fun x hx ↦ hd_xM x ⟨(by linarith : xM - r ≤ xM).trans hx.1.le, hx.2.le⟩ hx.1.ne')
  -- Signs and monotonicity around `xb` by splitting on `xm < xM` vs `xM < xm`.
  have hxb_mono :
      (StrictMonoOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          p.eval (xb - r) < 0 ∧ 0 < p.eval (xb + r)) ∨
        (StrictAntiOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          0 < p.eval (xb - r) ∧ p.eval (xb + r) < 0) := by
    rcases lt_or_gt_of_ne hp.xm_ne_xM with hlt | hgt
    · -- Case `xm < xb < xM`: positive on `(xm, xb)`, negative on `(xb, xM)`.
      have hxb_gt : xm < xb := by simpa [min_eq_left hlt.le] using hp.xb_between.1
      have hxb_lt : xb < xM := by simpa [max_eq_right hlt.le] using hp.xb_between.2
      have hxm_r_lt : xm + r < xb := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hdisj_mb_Icc ⟨by linarith, le_rfl⟩
          ⟨by linarith [abs_of_neg (sub_neg.mpr hxb_gt)], by linarith⟩
      have hxb_r_gt : xm < xb - r := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hdisj_mb_Icc
          ⟨by linarith [abs_of_neg (sub_neg.mpr hxb_gt)], by linarith⟩ ⟨le_rfl, by linarith⟩
      have hxb_r_lt : xb + r < xM := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hdisj_bM_Icc ⟨by linarith, le_rfl⟩
          ⟨by linarith [abs_of_neg (sub_neg.mpr hxb_lt)], by linarith⟩
      have hxM_r_gt : xb < xM - r := by
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp hdisj_bM_Icc
          ⟨by linarith [abs_of_neg (sub_neg.mpr hxb_lt)], by linarith⟩ ⟨le_rfl, by linarith⟩
      have hno_mb : ∀ x ∈ Set.Ioo xm xb, p.eval x ≠ 0 := by
        intro x hx
        apply hp.eval_ne_zero_of_notMem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx.1.ne', hx.2.ne, (hx.2.trans hxb_lt).ne⟩
      have hno_bM : ∀ x ∈ Set.Ioo xb xM, p.eval x ≠ 0 := by
        intro x hx
        apply hp.eval_ne_zero_of_notMem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(hxb_gt.trans hx.1).ne', hx.1.ne', hx.2.ne⟩
      have hxb_sub_pos : 0 < p.eval (xb - r) :=
        eval_pos_of_mem_Ioo_of_ne_zero ⟨by linarith, hxm_r_lt⟩ hxm_add_pos hno_mb
          (xb - r) ⟨hxb_r_gt, by linarith⟩
      have hxb_add_neg : p.eval (xb + r) < 0 :=
        eval_neg_of_mem_Ioo_of_ne_zero ⟨hxM_r_gt, by linarith⟩ hxM_sub_neg hno_bM
          (xb + r) ⟨by linarith, hxb_r_lt⟩
      have hxb_left := strictAntiOn_Icc_and_deriv_neg_of_lt (q := p) (a := xb - r) (b := xb)
        (by linarith) (by simpa [hp.eval_xb] using hxb_sub_pos)
        (fun x hx ↦ hd_xb x ⟨hx.1.le, hx.2.le.trans (by linarith)⟩ hx.2.ne)
      have hxb_right := strictAntiOn_Icc_and_deriv_neg_of_lt (q := p) (a := xb) (b := xb + r)
        (by linarith) (by simpa [hp.eval_xb] using hxb_add_neg)
        (fun x hx ↦ hd_xb x ⟨(by linarith : xb - r ≤ xb).trans hx.1.le, hx.2.le⟩ hx.1.ne')
      exact Or.inr ⟨strictAntiOn_Icc_union (by linarith) (by linarith) hxb_left.1 hxb_right.1,
        hxb_sub_pos, hxb_add_neg⟩
    · -- Case `xM < xb < xm`: negative on `(xM, xb)`, positive on `(xb, xm)`.
      have hxb_gt : xM < xb := by simpa [min_eq_right hgt.le] using hp.xb_between.1
      have hxb_lt : xb < xm := by simpa [max_eq_left hgt.le] using hp.xb_between.2
      have hxM_r_lt : xM + r < xb := by
        by_contra hle; push Not at hle
        exact Set.disjoint_right.mp hdisj_bM_Icc ⟨by linarith, le_rfl⟩
          ⟨by linarith [abs_of_pos (sub_pos.mpr hxb_gt)], by linarith⟩
      have hxb_r_gt : xM < xb - r := by
        by_contra hle; push Not at hle
        exact Set.disjoint_right.mp hdisj_bM_Icc
          ⟨by linarith [abs_of_pos (sub_pos.mpr hxb_gt)], by linarith⟩ ⟨le_rfl, by linarith⟩
      have hxb_r_lt : xb + r < xm := by
        by_contra hle; push Not at hle
        exact Set.disjoint_right.mp hdisj_mb_Icc ⟨by linarith, le_rfl⟩
          ⟨by linarith [abs_of_pos (sub_pos.mpr hxb_lt)], by linarith⟩
      have hxm_r_gt : xb < xm - r := by
        by_contra hle; push Not at hle
        exact Set.disjoint_right.mp hdisj_mb_Icc
          ⟨by linarith [abs_of_pos (sub_pos.mpr hxb_lt)], by linarith⟩ ⟨le_rfl, by linarith⟩
      have hno_Mb : ∀ x ∈ Set.Ioo xM xb, p.eval x ≠ 0 := by
        intro x hx
        apply hp.eval_ne_zero_of_notMem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(hx.2.trans hxb_lt).ne, hx.2.ne, hx.1.ne'⟩
      have hno_bm : ∀ x ∈ Set.Ioo xb xm, p.eval x ≠ 0 := by
        intro x hx
        apply hp.eval_ne_zero_of_notMem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx.2.ne, hx.1.ne', (hxb_gt.trans hx.1).ne'⟩
      have hxb_sub_neg : p.eval (xb - r) < 0 :=
        eval_neg_of_mem_Ioo_of_ne_zero ⟨by linarith, hxM_r_lt⟩ hxM_add_neg hno_Mb
          (xb - r) ⟨hxb_r_gt, by linarith⟩
      have hxb_add_pos : 0 < p.eval (xb + r) :=
        eval_pos_of_mem_Ioo_of_ne_zero ⟨hxm_r_gt, by linarith⟩ hxm_sub_pos hno_bm
          (xb + r) ⟨by linarith, hxb_r_lt⟩
      have hxb_left := strictMonoOn_Icc_and_deriv_pos_of_lt (q := p) (a := xb - r) (b := xb)
        (by linarith) (by simpa [hp.eval_xb] using hxb_sub_neg)
        (fun x hx ↦ hd_xb x ⟨hx.1.le, hx.2.le.trans (by linarith)⟩ hx.2.ne)
      have hxb_right := strictMonoOn_Icc_and_deriv_pos_of_lt (q := p) (a := xb) (b := xb + r)
        (by linarith) (by simpa [hp.eval_xb] using hxb_add_pos)
        (fun x hx ↦ hd_xb x ⟨(by linarith : xb - r ≤ xb).trans hx.1.le, hx.2.le⟩ hx.1.ne')
      exact Or.inl ⟨strictMonoOn_Icc_union (by linarith) (by linarith) hxb_left.1 hxb_right.1,
        hxb_sub_neg, hxb_add_pos⟩
  -- Compact lower bound for `|p.eval x|` outside the three open intervals.
  have hdeg : 0 < p.degree := by
    rw [degree_eq_natDegree hp.ne_zero]
    exact_mod_cast (by linarith [hp.three_le_natDegree] : 0 < p.natDegree)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    ((p.abs_tendsto_atTop hdeg).eventually_ge_atTop |p.eval 0|)
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp
    ((p.abs_tendsto_atBot hdeg).eventually_ge_atTop |p.eval 0|)
  let R := max (max R₁ (-R₂)) (max (max xm xM) xb + r)
  have hR_pos : 0 < R := by
    have : 0 < max (max xm xM) xb + r := by
      linarith [le_max_left (max xm xM) xb, le_max_left xm xM, hp.xm_pos]
    exact this.trans_le (le_max_right _ _)
  let U : Set ℝ :=
    Set.Ioo (xm - r) (xm + r) ∪ Set.Ioo (xb - r) (xb + r) ∪ Set.Ioo (xM - r) (xM + r)
  let K : Set ℝ := Set.Icc (-R) R \ U
  have hK_compact : IsCompact K :=
    isCompact_Icc.diff ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo)
  have h0K : (0 : ℝ) ∈ K := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    simp only [U, Set.mem_union, Set.mem_Ioo, not_or]
    exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, fun h ↦ by linarith⟩
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩
    (continuous_abs.comp p.differentiable.continuous).continuousOn
  let ε : ℝ := |p.eval x₀|
  have hε_pos : 0 < ε := by
    refine abs_pos.mpr (hp.eval_ne_zero_of_notMem x₀ ?_)
    have hx₀U : x₀ ∉ U := hx₀K.2
    simp only [U, Set.mem_union, Set.mem_Ioo, not_or] at hx₀U
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hx₀U.1.1 (h ▸ ⟨by linarith, by linarith⟩),
      fun h ↦ hx₀U.1.2 (h ▸ ⟨by linarith, by linarith⟩),
      fun h ↦ hx₀U.2 (h ▸ ⟨by linarith, by linarith⟩)⟩
  have hε_eval0 : ε ≤ |p.eval 0| := hx₀_min h0K
  have hout : ∀ x : ℝ, x ∉ Set.Ioo (xm - r) (xm + r) → x ∉ Set.Ioo (xb - r) (xb + r) →
      x ∉ Set.Ioo (xM - r) (xM + r) → ε ≤ |p.eval x| := by
    intro x hx1 hx2 hx3
    by_cases hxR : x ∈ Set.Icc (-R) R
    · exact hx₀_min ⟨hxR, by simp [U, hx1, hx2, hx3]⟩
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxR
      rcases hxR with hx_lt | hx_gt
      · exact hε_eval0.trans (hR₂ x (by
          linarith [le_max_right R₁ (-R₂),
            le_max_left (max R₁ (-R₂)) (max (max xm xM) xb + r)]))
      · exact hε_eval0.trans (hR₁ x (by
          linarith [le_max_left R₁ (-R₂),
            le_max_left (max R₁ (-R₂)) (max (max xm xM) xb + r)]))
  have hxm_sub_ε : ε ≤ p.eval (xm - r) := by
    have habs : ε ≤ |p.eval (xm - r)| := hout (xm - r) (fun h ↦ h.1.false)
      (fun h ↦ Set.disjoint_left.mp hdisj_mb_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ Set.disjoint_left.mp hdisj_mM_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
    rwa [abs_of_pos hxm_sub_pos] at habs
  have hxm_add_ε : ε ≤ p.eval (xm + r) := by
    have habs : ε ≤ |p.eval (xm + r)| := hout (xm + r) (fun h ↦ h.2.false)
      (fun h ↦ Set.disjoint_left.mp hdisj_mb_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ Set.disjoint_left.mp hdisj_mM_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
    rwa [abs_of_pos hxm_add_pos] at habs
  have hxM_sub_ε : p.eval (xM - r) ≤ -ε := by
    have habs : ε ≤ |p.eval (xM - r)| := hout (xM - r)
      (fun h ↦ Set.disjoint_right.mp hdisj_mM_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ Set.disjoint_right.mp hdisj_bM_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ h.1.false)
    rw [abs_of_neg hxM_sub_neg] at habs
    linarith
  have hxM_add_ε : p.eval (xM + r) ≤ -ε := by
    have habs : ε ≤ |p.eval (xM + r)| := hout (xM + r)
      (fun h ↦ Set.disjoint_right.mp hdisj_mM_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ Set.disjoint_right.mp hdisj_bM_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
      (fun h ↦ h.2.false)
    rw [abs_of_neg hxM_add_neg] at habs
    linarith
  have hxb_sub_abs : ε ≤ |p.eval (xb - r)| := hout (xb - r)
    (fun h ↦ Set.disjoint_right.mp hdisj_mb_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
    (fun h ↦ h.1.false)
    (fun h ↦ Set.disjoint_left.mp hdisj_bM_Icc ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self h))
  have hxb_add_abs : ε ≤ |p.eval (xb + r)| := hout (xb + r)
    (fun h ↦ Set.disjoint_right.mp hdisj_mb_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
    (fun h ↦ h.2.false)
    (fun h ↦ Set.disjoint_left.mp hdisj_bM_Icc ⟨by linarith, le_rfl⟩ (Ioo_subset_Icc_self h))
  have hxb_final :
      (StrictMonoOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          p.eval (xb - r) ≤ -ε ∧ ε ≤ p.eval (xb + r)) ∨
        (StrictAntiOn p.eval (Set.Icc (xb - r) (xb + r)) ∧
          ε ≤ p.eval (xb - r) ∧ p.eval (xb + r) ≤ -ε) := by
    rcases hxb_mono with ⟨hm, hs, ha⟩ | ⟨ha, hs, ha'⟩
    · refine Or.inl ⟨hm, ?_, ?_⟩
      · rw [abs_of_neg hs] at hxb_sub_abs; linarith
      · rwa [abs_of_pos ha] at hxb_add_abs
    · refine Or.inr ⟨ha, ?_, ?_⟩
      · rwa [abs_of_pos hs] at hxb_sub_abs
      · rw [abs_of_neg ha'] at hxb_add_abs; linarith
  refine ⟨r, hr, ε, hε_pos, hε_eval0, hdisj_mb, hdisj_mM, hdisj_bM,
    fun x hx ↦ hxm_r.trans hx.1, fun x hx ↦ hxb_r.trans hx.1, fun x hx ↦ hxM_r.trans hx.1,
    fun x hx ↦ hxm_Icc x (Ioo_subset_Icc_self hx), hxm_sub_ε, hxm_add_ε, hxm_left.1, hxm_right.1,
    fun x hx ↦ hd_xm x (Ioo_subset_Icc_self hx.1) hx.2,
    fun x hx ↦ hxM_Icc x (Ioo_subset_Icc_self hx), hxM_sub_ε, hxM_add_ε, hxM_left.1, hxM_right.1,
    fun x hx ↦ hd_xM x (Ioo_subset_Icc_self hx.1) hx.2,
    hxb_final, fun x hx ↦ hd_xb x (Ioo_subset_Icc_self hx.1) hx.2, hout⟩

private lemma Ioo_lt_of_disjoint {a b r : ℝ} (hab : a < b)
    (hdisj : Disjoint (Set.Ioo (a - r) (a + r)) (Set.Ioo (b - r) (b + r))) :
    ∀ x ∈ Set.Ioo (a - r) (a + r), ∀ y ∈ Set.Ioo (b - r) (b + r), x < y := by
  intro x hx y hy
  have hle : a + r ≤ b - r := by
    by_contra hlt
    push Not at hlt
    have hm : (a + b) / 2 ∈ Set.Ioo (a - r) (a + r) ∩ Set.Ioo (b - r) (b + r) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_left.mp hdisj hm.1 hm.2
  linarith [hx.2, hle, hy.1]

/-- For an admissible polynomial `p`, there exists `ε > 0` such that `p.eval 0 ∉ (-ε, ε)`,
`-(p.eval 0) ∉ (-ε, ε)`, and for every `c ∈ (-ε, ε)` the equation `p.eval x + c = 0` has
exactly three positive real roots `x₁ < x₂ < x₃`, all with nonzero derivative when `c ≠ 0`. -/
theorem exists_eps_three_roots (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ ε > 0,
      ε ≤ |p.eval 0| ∧
      p.eval 0 ∉ Set.Ioo (-ε) ε ∧
      -(p.eval 0) ∉ Set.Ioo (-ε) ε ∧
      ∀ c ∈ Set.Ioo (-ε) ε, ∃ x₁ x₂ x₃ : ℝ,
        0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
        {x : ℝ | p.eval x + c = 0} = {x₁, x₂, x₃} ∧
        (c ≠ 0 → p.derivative.eval x₁ ≠ 0 ∧ p.derivative.eval x₂ ≠ 0 ∧
          p.derivative.eval x₃ ≠ 0) := by
  obtain ⟨r, hr, ε, hε, hε0, hdisj_mb, _, hdisj_bM, hpos_m, hpos_b, hpos_M,
    hm_sgn, hm_sub, hm_add, hm_anti, hm_mono, hdm,
    hM_sgn, hM_sub, hM_add, hM_mono, hM_anti, hdM,
    hb_branch, hdb, hout⟩ := hp.exists_local_extrema_neighborhoods
  refine ⟨ε, hε, hε0, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact (abs_lt.mpr ⟨h1, h2⟩).not_ge hε0
  · rintro ⟨h1, h2⟩
    have hlt : |p.eval 0| < ε := by
      rw [← abs_neg]
      exact abs_lt.mpr ⟨h1, h2⟩
    exact hlt.not_ge hε0
  · intro c hc
    have hc_abs : |c| < ε := abs_lt.mpr ⟨hc.1, hc.2⟩
    have hno_out : ∀ x : ℝ, p.eval x + c = 0 →
        x ∈ Set.Ioo (xm - r) (xm + r) ∨ x ∈ Set.Ioo (xb - r) (xb + r) ∨
          x ∈ Set.Ioo (xM - r) (xM + r) := by
      intro x hx
      by_contra hnot
      simp only [not_or] at hnot
      have hge := hout x hnot.1 hnot.2.1 hnot.2.2
      have heq : |p.eval x| = |c| := by
        have hpx : p.eval x = -c := eq_neg_of_add_eq_zero_left hx
        rw [hpx, abs_neg]
      linarith
    -- Unique root in `Ioo (xb - r) (xb + r)` for all `c ∈ Ioo (-ε) ε`.
    obtain ⟨xb', hxb'_mem, hxb'_eq, hxb'_uniq⟩ :
        ∃ xb' ∈ Set.Ioo (xb - r) (xb + r), p.eval xb' + c = 0 ∧
          ∀ x ∈ Set.Ioo (xb - r) (xb + r), p.eval x + c = 0 → x = xb' := by
      rcases hb_branch with ⟨hb_mono, hb_sub, hb_add⟩ | ⟨hb_anti, hb_sub, hb_add⟩
      · obtain ⟨xb', ⟨hxb'_mem, hxb'_val⟩, hxb'_u⟩ := existsUnique_Ioo_of_strictMonoOn
          (f := p.eval) (y := -c) (by linarith : xb - r < xb + r)
          p.differentiable.continuous.continuousOn hb_mono
          (by linarith [hc.2]) (by linarith [hc.1])
        refine ⟨xb', hxb'_mem, by linarith, fun x hx hxc ↦ hxb'_u x ⟨hx, by linarith⟩⟩
      · obtain ⟨xb', ⟨hxb'_mem, hxb'_val⟩, hxb'_u⟩ := existsUnique_Ioo_of_strictAntiOn
          (f := p.eval) (y := -c) (by linarith : xb - r < xb + r)
          p.differentiable.continuous.continuousOn hb_anti
          (by linarith [hc.2]) (by linarith [hc.1])
        refine ⟨xb', hxb'_mem, by linarith, fun x hx hxc ↦ hxb'_u x ⟨hx, by linarith⟩⟩
    have hxb'_pos : 0 < xb' := hpos_b hxb'_mem
    have hdb_xb' : c ≠ 0 → p.derivative.eval xb' ≠ 0 := by
      intro hc0
      refine hdb xb' ⟨hxb'_mem, fun h ↦ hc0 ?_⟩
      rw [h, hp.eval_xb, zero_add] at hxb'_eq
      exact hxb'_eq
    -- Case split on `c < 0`, `c = 0`, `0 < c`.
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · -- `c < 0`: two roots near `xm`, one near `xb`, zero near `xM`.
      obtain ⟨um₁, hum₁_mem, um₂, hum₂_mem, hum₁_eq, hum₂_eq, hdm₁, hdm₂, hm_uniq⟩ :=
        exists_two_roots_Ioo_of_anti_mono hr hp.eval_xm hm_sub hm_add hm_anti hm_mono hdm
          ⟨hc.1, hc_neg⟩
      have hum₁_m : um₁ ∈ Set.Ioo (xm - r) (xm + r) := ⟨hum₁_mem.1, hum₁_mem.2.trans (by linarith)⟩
      have hum₂_m : um₂ ∈ Set.Ioo (xm - r) (xm + r) :=
        ⟨(by linarith : xm - r < xm).trans hum₂_mem.1, hum₂_mem.2⟩
      have hum₁_lt_um₂ : um₁ < um₂ := hum₁_mem.2.trans hum₂_mem.1
      have hno_M : ∀ x ∈ Set.Ioo (xM - r) (xM + r), p.eval x + c ≠ 0 :=
        fun x hx ↦ by linarith [(hM_sgn x hx).1]
      rcases lt_or_gt_of_ne hp.xm_ne_xM with h_mM | h_Mm
      · have hxb_gt : xm < xb := by simpa [min_eq_left h_mM.le] using hp.xb_between.1
        have hum₂_lt_xb' : um₂ < xb' := Ioo_lt_of_disjoint hxb_gt hdisj_mb um₂ hum₂_m xb' hxb'_mem
        refine ⟨um₁, um₂, xb', hpos_m hum₁_m, hum₁_lt_um₂, hum₂_lt_xb', ?_,
          fun _ ↦ ⟨hdm₁, hdm₂, hdb_xb' hc_neg.ne⟩⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hxc ↦ ?_, ?_⟩
        · rcases hno_out x hxc with hx | hx | hx
          · rcases (hm_uniq x hx).mp hxc with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hxb'_uniq x hx hxc))
          · exact (hno_M x hx hxc).elim
        · rintro (rfl | rfl | rfl) <;> assumption
      · have hxb_lt : xb < xm := by simpa [max_eq_left h_Mm.le] using hp.xb_between.2
        have hxb'_lt_um₁ : xb' < um₁ :=
          Ioo_lt_of_disjoint hxb_lt hdisj_mb.symm xb' hxb'_mem um₁ hum₁_m
        refine ⟨xb', um₁, um₂, hxb'_pos, hxb'_lt_um₁, hum₁_lt_um₂, ?_,
          fun _ ↦ ⟨hdb_xb' hc_neg.ne, hdm₁, hdm₂⟩⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hxc ↦ ?_, ?_⟩
        · rcases hno_out x hxc with hx | hx | hx
          · rcases (hm_uniq x hx).mp hxc with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact Or.inl (hxb'_uniq x hx hxc)
          · exact (hno_M x hx hxc).elim
        · rintro (rfl | rfl | rfl) <;> assumption
    · -- `c = 0`: roots are `{min xm xM, xb, max xm xM}`.
      have h0_eq : {x : ℝ | p.eval x + 0 = 0} = {xm, xb, xM} := by
        ext x
        simp only [Set.mem_ofPred_eq, add_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx0 ↦ ?_, ?_⟩
        · by_contra hnot
          exact hp.eval_ne_zero_of_notMem x (by simpa using hnot) hx0
        · rintro (rfl | rfl | rfl)
          · exact hp.eval_xm
          · exact hp.eval_xb
          · exact hp.eval_xM
      rcases lt_or_gt_of_ne hp.xm_ne_xM with h_mM | h_Mm
      · have hxb_gt : xm < xb := by simpa [min_eq_left h_mM.le] using hp.xb_between.1
        have hxb_lt : xb < xM := by simpa [max_eq_right h_mM.le] using hp.xb_between.2
        refine ⟨xm, xb, xM, hp.xm_pos, hxb_gt, hxb_lt, h0_eq, fun hc0 ↦ (hc0 rfl).elim⟩
      · have hxb_gt : xM < xb := by simpa [min_eq_right h_Mm.le] using hp.xb_between.1
        have hxb_lt : xb < xm := by simpa [max_eq_left h_Mm.le] using hp.xb_between.2
        refine ⟨xM, xb, xm, hp.xM_pos, hxb_gt, hxb_lt, ?_, fun hc0 ↦ (hc0 rfl).elim⟩
        rw [h0_eq]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
    · -- `0 < c`: two roots near `xM`, one near `xb`, zero near `xm`.
      obtain ⟨vM₁, hvM₁_mem, vM₂, hvM₂_mem, hvM₁_eq, hvM₂_eq, hdM₁, hdM₂, hM_uniq⟩ :=
        exists_two_roots_Ioo_of_mono_anti hr hp.eval_xM hM_sub hM_add hM_mono hM_anti hdM
          ⟨hc_pos, hc.2⟩
      have hvM₁_M : vM₁ ∈ Set.Ioo (xM - r) (xM + r) := ⟨hvM₁_mem.1, hvM₁_mem.2.trans (by linarith)⟩
      have hvM₂_M : vM₂ ∈ Set.Ioo (xM - r) (xM + r) :=
        ⟨(by linarith : xM - r < xM).trans hvM₂_mem.1, hvM₂_mem.2⟩
      have hvM₁_lt_vM₂ : vM₁ < vM₂ := hvM₁_mem.2.trans hvM₂_mem.1
      have hno_m : ∀ x ∈ Set.Ioo (xm - r) (xm + r), p.eval x + c ≠ 0 :=
        fun x hx ↦ by linarith [(hm_sgn x hx).1]
      rcases lt_or_gt_of_ne hp.xm_ne_xM with h_mM | h_Mm
      · have hxb_lt : xb < xM := by simpa [max_eq_right h_mM.le] using hp.xb_between.2
        have hxb'_lt_vM₁ : xb' < vM₁ :=
          Ioo_lt_of_disjoint hxb_lt hdisj_bM xb' hxb'_mem vM₁ hvM₁_M
        refine ⟨xb', vM₁, vM₂, hxb'_pos, hxb'_lt_vM₁, hvM₁_lt_vM₂, ?_,
          fun _ ↦ ⟨hdb_xb' hc_pos.ne', hdM₁, hdM₂⟩⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hxc ↦ ?_, ?_⟩
        · rcases hno_out x hxc with hx | hx | hx
          · exact (hno_m x hx hxc).elim
          · exact Or.inl (hxb'_uniq x hx hxc)
          · rcases (hM_uniq x hx).mp hxc with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl) <;> assumption
      · have hxb_gt : xM < xb := by simpa [min_eq_right h_Mm.le] using hp.xb_between.1
        have hvM₂_lt_xb' : vM₂ < xb' :=
          Ioo_lt_of_disjoint hxb_gt hdisj_bM.symm vM₂ hvM₂_M xb' hxb'_mem
        refine ⟨vM₁, vM₂, xb', hpos_M hvM₁_M, hvM₁_lt_vM₂, hvM₂_lt_xb', ?_,
          fun _ ↦ ⟨hdM₁, hdM₂, hdb_xb' hc_pos.ne'⟩⟩
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hxc ↦ ?_, ?_⟩
        · rcases hno_out x hxc with hx | hx | hx
          · exact (hno_m x hx hxc).elim
          · exact Or.inr (Or.inr (hxb'_uniq x hx hxc))
          · rcases (hM_uniq x hx).mp hxc with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl) <;> assumption

/-- There exists `r₀ > 0` such that `p.eval` is nonnegative on `(xm - r₀, xm + r₀)` and vanishes
there exclusively at `xm`. -/
theorem exists_xm_pos_neighborhood (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r₀ > 0, ∀ x ∈ Set.Ioo (xm - r₀) (xm + r₀), 0 ≤ p.eval x ∧ (p.eval x = 0 ↔ x = xm) := by
  obtain ⟨r, hr, _, _, _, _, _, _, _, _, _, hxm, _⟩ := hp.exists_local_extrema_neighborhoods
  exact ⟨r, hr, hxm⟩

/-- There exists `r₀ > 0` such that `p.eval` is nonpositive on `(xM - r₀, xM + r₀)` and vanishes
there exclusively at `xM`. -/
theorem exists_xM_neg_neighborhood (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r₀ > 0, ∀ x ∈ Set.Ioo (xM - r₀) (xM + r₀), p.eval x ≤ 0 ∧ (p.eval x = 0 ↔ x = xM) := by
  obtain ⟨r, hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hxM, _⟩ :=
    hp.exists_local_extrema_neighborhoods
  exact ⟨r, hr, hxM⟩

/-- Near `xm`, for every small `c < 0` the equation `p.eval x + c = 0` splits into two distinct
positive roots in `(xm - r, xm)` and `(xm, xm + r)`. -/
theorem exists_xm_splitting (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∃ ε > 0,
      Set.Ioo (xm - r) (xm + r) ⊆ Set.Ioi 0 ∧
      ∀ c ∈ Set.Ioo (-ε) 0, ∃ x₁ ∈ Set.Ioo (xm - r) xm, ∃ x₂ ∈ Set.Ioo xm (xm + r),
        p.eval x₁ + c = 0 ∧ p.eval x₂ + c = 0 ∧
        p.derivative.eval x₁ ≠ 0 ∧ p.derivative.eval x₂ ≠ 0 ∧
        ∀ x ∈ Set.Ioo (xm - r) (xm + r), p.eval x + c = 0 ↔ x = x₁ ∨ x = x₂ := by
  obtain ⟨r, hr, ε, hε, _, _, _, _, hpos_m, _, _, _, hm_sub, hm_add, hm_anti, hm_mono, hdm, _⟩ :=
    hp.exists_local_extrema_neighborhoods
  exact ⟨r, hr, ε, hε, hpos_m, fun c hc ↦
    exists_two_roots_Ioo_of_anti_mono hr hp.eval_xm hm_sub hm_add hm_anti hm_mono hdm hc⟩

/-- Near `xM`, for every small `c > 0` the equation `p.eval x + c = 0` splits into two distinct
positive roots in `(xM - r, xM)` and `(xM, xM + r)`. -/
theorem exists_xM_splitting (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∃ ε > 0,
      Set.Ioo (xM - r) (xM + r) ⊆ Set.Ioi 0 ∧
      ∀ c ∈ Set.Ioo 0 ε, ∃ x₁ ∈ Set.Ioo (xM - r) xM, ∃ x₂ ∈ Set.Ioo xM (xM + r),
        p.eval x₁ + c = 0 ∧ p.eval x₂ + c = 0 ∧
        p.derivative.eval x₁ ≠ 0 ∧ p.derivative.eval x₂ ≠ 0 ∧
        ∀ x ∈ Set.Ioo (xM - r) (xM + r), p.eval x + c = 0 ↔ x = x₁ ∨ x = x₂ := by
  obtain ⟨r, hr, ε, hε, _, _, _, _, _, _, hpos_M,
    _, _, _, _, _, _, _, hM_sub, hM_add, hM_mono, hM_anti, hdM, _⟩ :=
    hp.exists_local_extrema_neighborhoods
  exact ⟨r, hr, ε, hε, hpos_M, fun c hc ↦
    exists_two_roots_Ioo_of_mono_anti hr hp.eval_xM hM_sub hM_add hM_mono hM_anti hdM hc⟩

/-- Near `xm`, for every `c > 0` the function `p.eval x + c` is strictly positive, witnessing
vanishing of the root at `xm`. -/
theorem exists_xm_vanishing (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∀ c > 0, ∀ x ∈ Set.Ioo (xm - r) (xm + r), 0 < p.eval x + c := by
  obtain ⟨r, hr, hpos⟩ := hp.exists_xm_pos_neighborhood
  exact ⟨r, hr, fun c hc x hx ↦ add_pos_of_nonneg_of_pos (hpos x hx).1 hc⟩

/-- Near `xM`, for every `c < 0` the function `p.eval x + c` is strictly negative, witnessing
vanishing of the root at `xM`. -/
theorem exists_xM_vanishing (hp : IsAdmissibleBifurcationPoly p xm xb xM) :
    ∃ r > 0, ∀ c < 0, ∀ x ∈ Set.Ioo (xM - r) (xM + r), p.eval x + c < 0 := by
  obtain ⟨r, hr, hneg⟩ := hp.exists_xM_neg_neighborhood
  exact ⟨r, hr, fun c hc x hx ↦ add_neg_of_nonpos_of_neg (hneg x hx).1 hc⟩

end IsAdmissibleBifurcationPoly

/-! ### Concrete example `(x - 3)^2 (x - 2) (x - 1)^2` -/

/-- The explicit polynomial `p₀(x) = (x - 3)^2 * (x - 2) * (x - 1)^2` with local minimum at `3`,
intermediate root at `2`, and local maximum at `1`. -/
noncomputable def concretePoly : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 2) *
    (Polynomial.X - Polynomial.C 1) ^ 2

/-- Definitional unfolding of `concretePoly`. -/
theorem concretePoly_def :
    concretePoly = (Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 2) *
      (Polynomial.X - Polynomial.C 1) ^ 2 := by
  rfl

/-- Evaluation formula for `concretePoly`. -/
@[simp]
theorem concretePoly_eval (x : ℝ) :
    concretePoly.eval x = (x - 3) ^ 2 * (x - 2) * (x - 1) ^ 2 := by
  simp [concretePoly_def]

/-- `concretePoly` is an admissible bifurcation polynomial with `xm = 3`, `xb = 2`, `xM = 1`. -/
theorem isAdmissibleBifurcationPoly_concretePoly :
    IsAdmissibleBifurcationPoly concretePoly 3 2 1 where
  xm_pos := by norm_num
  xM_pos := by norm_num
  isLocalMin_xm := by
    refine Filter.Eventually.mono
      (Ioo_mem_nhds (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)) ?_
    intro x hx
    simp only [concretePoly_eval]
    have h2 : 0 ≤ x - 2 := by linarith [hx.1]
    have h3 : (3 - 3 : ℝ) ^ 2 * (3 - 2) * (3 - 1) ^ 2 = 0 := by norm_num
    rw [h3]
    positivity
  eval_xm := by norm_num
  isLocalMax_xM := by
    refine Filter.Eventually.mono
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)) ?_
    intro x hx
    simp only [concretePoly_eval]
    have h2 : x - 2 ≤ 0 := by linarith [hx.2]
    have hsq1 : 0 ≤ (x - 3) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hmul : (x - 3) ^ 2 * (x - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsq1 h2
    have h1 : (1 - 3 : ℝ) ^ 2 * (1 - 2) * (1 - 1) ^ 2 = 0 := by norm_num
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg hmul hsq2
  eval_xM := by norm_num
  xb_between := by norm_num
  eval_xb := by norm_num
  eval_ne_zero_of_notMem c hc := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    simp only [concretePoly_eval]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hc.1))
      (sub_ne_zero.mpr hc.2.1)) (pow_ne_zero 2 (sub_ne_zero.mpr hc.2.2))

/-- At `x = 2`, the derivative of `concretePoly` equals `1`. -/
theorem derivative_eval_two_concretePoly : concretePoly.derivative.eval 2 = 1 := by
  rw [concretePoly_def]
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  norm_num

/-! ### Transversality counterexample and characterization -/

/-- Counterexample polynomial `(x - 3)^2 * (x - 2)^3 * (x - 1)^2`, which satisfies
`IsAdmissibleBifurcationPoly` at `(3, 2, 1)` while having vanishing derivative at `x = 2`. -/
noncomputable def erratumPoly : Polynomial ℝ :=
  (Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 2) ^ 3 *
    (Polynomial.X - Polynomial.C 1) ^ 2

/-- Definitional unfolding of `erratumPoly`. -/
theorem erratumPoly_def :
    erratumPoly = (Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 2) ^ 3 *
      (Polynomial.X - Polynomial.C 1) ^ 2 := by
  rfl

/-- Evaluation formula for `erratumPoly`. -/
@[simp]
theorem erratumPoly_eval (x : ℝ) :
    erratumPoly.eval x = (x - 3) ^ 2 * (x - 2) ^ 3 * (x - 1) ^ 2 := by
  simp [erratumPoly_def]

/-- `erratumPoly` satisfies every field of `IsAdmissibleBifurcationPoly` with `(3, 2, 1)`. -/
theorem isAdmissibleBifurcationPoly_erratumPoly :
    IsAdmissibleBifurcationPoly erratumPoly 3 2 1 where
  xm_pos := by norm_num
  xM_pos := by norm_num
  isLocalMin_xm := by
    refine Filter.Eventually.mono
      (Ioo_mem_nhds (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)) ?_
    intro x hx
    simp only [erratumPoly_eval]
    have h2 : 0 ≤ x - 2 := by linarith [hx.1]
    have h3 : (3 - 3 : ℝ) ^ 2 * (3 - 2) ^ 3 * (3 - 1) ^ 2 = 0 := by norm_num
    rw [h3]
    positivity
  eval_xm := by norm_num
  isLocalMax_xM := by
    refine Filter.Eventually.mono
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)) ?_
    intro x hx
    simp only [erratumPoly_eval]
    have h2 : x - 2 ≤ 0 := by linarith [hx.2]
    have h3 : (x - 2) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h2
    have hsq1 : 0 ≤ (x - 3) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
    have hmul : (x - 3) ^ 2 * (x - 2) ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsq1 h3
    have h1 : (1 - 3 : ℝ) ^ 2 * (1 - 2) ^ 3 * (1 - 1) ^ 2 = 0 := by norm_num
    rw [h1]
    exact mul_nonpos_of_nonpos_of_nonneg hmul hsq2
  eval_xM := by norm_num
  xb_between := by norm_num
  eval_xb := by norm_num
  eval_ne_zero_of_notMem c hc := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    simp only [erratumPoly_eval]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hc.1))
      (pow_ne_zero 3 (sub_ne_zero.mpr hc.2.1))) (pow_ne_zero 2 (sub_ne_zero.mpr hc.2.2))

/-- At `x = 2`, the derivative of `erratumPoly` vanishes. -/
theorem derivative_eval_two_erratumPoly : erratumPoly.derivative.eval 2 = 0 := by
  rw [erratumPoly_def]
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  norm_num

/-- The tangent space of the graph `t ↦ (t, p.eval t)` at `x` is spanned by `(1, p'(x))`. -/
theorem range_fderiv_graph_eq_span (p : Polynomial ℝ) (x : ℝ) :
    LinearMap.range
        ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, p.eval t]) x :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Submodule.span ℝ {WithLp.toLp 2 ![1, p.derivative.eval x]} := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![t, p.eval t]) ![1, p.derivative.eval x] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · dsimp only
      exact hasDerivAt_id x
    · dsimp only
      exact p.hasDerivAt x
  have hL : HasFDerivAt (fun t : ℝ ↦ WithLp.toLp 2 ![t, p.eval t])
      (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![1, p.derivative.eval x])) x :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt).comp x hpi.hasFDerivAt
  rw [hL.fderiv]
  ext v
  simp only [ContinuousLinearMap.coe_coe, LinearMap.mem_range, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext i
    fin_cases i <;> simp
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext i
    fin_cases i <;> simp

private lemma range_fderiv_xAxis_eq_span (x : ℝ) :
    LinearMap.range
        ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, (0 : ℝ)]) x :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
  simpa using range_fderiv_graph_eq_span 0 x

/-- In `ℝ^2`, the tangent line to the graph of `p` at `(xb, p(xb))` and the `x`-axis are
transverse (`span {(1, p'(xb))} ⊔ span {(1, 0)} = ⊤`) if and only if `p.derivative.eval xb ≠ 0`. -/
theorem transversal_graph_iff_derivative_ne_zero (p : Polynomial ℝ) (xb : ℝ) :
    Submodule.span ℝ {WithLp.toLp 2 ![1, p.derivative.eval xb]} ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} = ⊤ ↔ p.derivative.eval xb ≠ 0 := by
  constructor
  · intro htop hd
    have hmem : WithLp.toLp 2 ![0, (1 : ℝ)] ∈
        Submodule.span ℝ {WithLp.toLp 2 ![1, p.derivative.eval xb]} ⊔
          Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
      rw [htop]
      trivial
    rw [hd, sup_idem, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ha
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ha
    simp at h0 h1
  · intro hd
    rw [Submodule.eq_top_iff']
    intro w
    rw [Submodule.mem_sup]
    refine ⟨(w 1 / p.derivative.eval xb) • WithLp.toLp 2 ![1, p.derivative.eval xb],
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
      (w 0 - w 1 / p.derivative.eval xb) • WithLp.toLp 2 ![1, 0],
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; field_simp

/-- The graph of `concretePoly` and the `x`-axis intersect transversally at `(2, 0)`. -/
theorem transversal_graph_concretePoly :
    Submodule.span ℝ {WithLp.toLp 2 ![1, concretePoly.derivative.eval 2]} ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} = ⊤ :=
  (transversal_graph_iff_derivative_ne_zero concretePoly 2).mpr
    (by rw [derivative_eval_two_concretePoly]; exact one_ne_zero)

/-- The graph of `erratumPoly` and the `x`-axis do not intersect transversally at `(2, 0)`. -/
theorem not_transversal_graph_erratumPoly :
    Submodule.span ℝ {WithLp.toLp 2 ![1, erratumPoly.derivative.eval 2]} ⊔
      Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} ≠ ⊤ := by
  rw [ne_eq, transversal_graph_iff_derivative_ne_zero, not_not]
  exact derivative_eval_two_erratumPoly

/-- The `fderiv` ranges of the graph parameterization of `erratumPoly` and the `x`-axis at `2`
do not span `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_transversal_fderiv_graph_erratumPoly :
    LinearMap.range
        ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, erratumPoly.eval t]) 2 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊔
      LinearMap.range
        ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, (0 : ℝ)]) 2 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ ⊤ := by
  rw [range_fderiv_graph_eq_span, range_fderiv_xAxis_eq_span]
  exact not_transversal_graph_erratumPoly

/-- Formal refutation of the unqualified transversality claim at `(xb, 0)`
(`arXiv:2508.01104v1`, Section 2, line 105): admissibility alone does not imply that
the graph of `p` meets the `x`-axis transversally at `(xb, 0)`. -/
theorem not_forall_admissible_transversal_graph :
    ¬ ∀ (p : Polynomial ℝ) (xm xb xM : ℝ), IsAdmissibleBifurcationPoly p xm xb xM →
      LinearMap.range
          ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, p.eval t]) xb :
            ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ⊔
        LinearMap.range
          ((fderiv ℝ (fun t : ℝ ↦ WithLp.toLp 2 ![t, (0 : ℝ)]) xb :
            ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊤ :=
  fun h ↦ not_transversal_fderiv_graph_erratumPoly (h erratumPoly 3 2 1
    isAdmissibleBifurcationPoly_erratumPoly)

end Papers.arxiv_2508_01104
