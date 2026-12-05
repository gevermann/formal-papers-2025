module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00207.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import TauCeti.Analysis.Convex.Uniform.Modulus
public import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import PaperLib.Analysis.NormedSpace.SuperReflexive

/-!
# Theorem 3.8 (Espínola–Hosseini–Nourouzi 2015): Characteristic of Convexity and Non-Expansive Maps

This module formalizes the characteristic of convexity $\varepsilon_0(X)$, the repaired strict
fixed point theorem for multivalued non-expansive operators on weakly compact convex subsets of
Banach spaces, and Counterexample 1 (unconstrained sequence) to the transcription of Theorem 3.8
in Section 3 of Cristina Gheorghe and Adrian Petrușel, *"Strict fixed point problem, stability
results and retraction displacement condition for Picard operators"* (`arXiv:2503.00207`,
`main.tex` lines 552–558); Counterexample 2 (reflexive space with $\varepsilon_0 \le \frac{1}{2}$
and $x_n \in C$) is formalized in `Papers.arxiv_2503_00207.EspinolaCounterexample`:

- **Characteristic of convexity $\varepsilon_0(E)$**: defined via `TauCeti.modulusOfConvexity` as
  $\varepsilon_0(E) := \sup\{\varepsilon \in [0, 2] : \delta_E(\varepsilon) = 0\}$, together with
  its equivalence `uniformConvexSpace_iff_characteristicOfConvexity_eq_zero` to
  `UniformConvexSpace E`.
- **Repaired Theorem 3.8 on weakly compact convex sets**:
  `espinola_hosseini_nourouzi_strictFixedPoints_nonempty` and
  `espinola_hosseini_nourouzi_strictFixedPoints_inter_nonempty` prove
  $\mathrm{SFix}(T) \ne \emptyset$ (and $(\mathrm{SFix}(T) \cap C) \ne \emptyset$ when
  $T(C) \subseteq C$) for a non-expansive multivalued operator $T$ on a real Banach space $E$
  with $\varepsilon_0(E) = 0$, a nonempty weakly compact convex subset $C \subseteq E$, and an
  approximate endpoint sequence $(x_n)$ in $C$ with $\sup_{z \in T(x_n)} \|x_n - z\| \to 0$.
- **Counterexample 1**: `espinola_hosseini_nourouzi_counterexample_unconstrained_seq` shows that
  on $E = \mathbb{R}$ ($\varepsilon_0(\mathbb{R}) = 0 \le 1$) with $C = [0, 1]$, dropping
  $x_n \in C$ allows $\mathrm{SFix}(T) = \emptyset$. See
  `Papers.arxiv_2503_00207.EspinolaCounterexample` for Counterexample 2
  (`espinola_hosseini_nourouzi_counterexample_characteristic_le_one`).
-/

public section

namespace Papers.arxiv_2503_00207

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Characteristic of Convexity -/

section CharacteristicOfConvexity

/-- The characteristic of convexity $\varepsilon_0(E) := \sup\{\varepsilon \in [0, 2] :
\delta_E(\varepsilon) = 0\}$ of a seminormed space $E$, built on `TauCeti.modulusOfConvexity`
(`main.tex` line 553). -/
noncomputable def characteristicOfConvexity (E : Type*) [SeminormedAddCommGroup E] : ℝ :=
  sSup {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 2 ∧ TauCeti.modulusOfConvexity E ε = 0}

lemma characteristicOfConvexity_def (E : Type*) [SeminormedAddCommGroup E] :
    characteristicOfConvexity E =
      sSup {ε : ℝ | ε ∈ Set.Icc (0 : ℝ) 2 ∧ TauCeti.modulusOfConvexity E ε = 0} := by rfl

theorem characteristicOfConvexity_nonneg (E : Type*) [SeminormedAddCommGroup E] :
    0 ≤ characteristicOfConvexity E := by
  rw [characteristicOfConvexity_def]
  exact Real.sSup_nonneg fun ε hε ↦ hε.1.1

theorem characteristicOfConvexity_le_two (E : Type*) [SeminormedAddCommGroup E] :
    characteristicOfConvexity E ≤ 2 := by
  rw [characteristicOfConvexity_def]
  exact Real.sSup_le (fun ε hε ↦ hε.1.2) (by norm_num)

theorem characteristicOfConvexity_le_of_modulusOfConvexity_pos {E : Type*}
    [SeminormedAddCommGroup E] {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ ε ∈ Set.Ioc c 2, 0 < TauCeti.modulusOfConvexity E ε) :
    characteristicOfConvexity E ≤ c := by
  rw [characteristicOfConvexity_def]
  refine Real.sSup_le (fun ε hε ↦ ?_) hc
  by_contra hgt
  push Not at hgt
  exact ne_of_gt (hpos ε ⟨hgt, hε.1.2⟩) hε.2

/-- A real seminormed space is uniformly convex if and only if its characteristic of convexity
equals $0$. -/
theorem uniformConvexSpace_iff_characteristicOfConvexity_eq_zero (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    UniformConvexSpace E ↔ characteristicOfConvexity E = 0 := by
  constructor
  · intro hUC
    refine le_antisymm ?_ (characteristicOfConvexity_nonneg E)
    exact characteristicOfConvexity_le_of_modulusOfConvexity_pos le_rfl
      fun ε hε ↦ TauCeti.modulusOfConvexity_pos E hε.1
  · intro h0
    rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
    intro ε hε
    by_cases h2 : ε ≤ 2
    · refine lt_of_le_of_ne (TauCeti.modulusOfConvexity_nonneg E ε) ?_
      intro hzero
      have hbdd : BddAbove {t : ℝ | t ∈ Set.Icc (0 : ℝ) 2 ∧ TauCeti.modulusOfConvexity E t = 0} :=
        ⟨2, fun _ ht ↦ ht.1.2⟩
      have hle : ε ≤ characteristicOfConvexity E :=
        le_csSup hbdd ⟨⟨hε.le, h2⟩, hzero.symm⟩
      linarith
    · push Not at h2
      rw [TauCeti.modulusOfConvexity_eq_one_of_two_lt E h2]
      exact zero_lt_one

theorem characteristicOfConvexity_real : characteristicOfConvexity ℝ = 0 :=
  (uniformConvexSpace_iff_characteristicOfConvexity_eq_zero ℝ).mp inferInstance

end CharacteristicOfConvexity

/-! ### Hausdorff Distance and Supremum Norm Formula -/

section HausdorffNormFormula

/-- For a nonempty bounded set $A$ in a seminormed group $E$, the Pompeiu–Hausdorff distance
$H(\{x\}, A)$ equals $\sup_{z \in A} \|x - z\|$ (`main.tex` line 555). -/
theorem hausdorffDist_singleton_left_eq_sSup_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (x : E) {A : Set E} (hA_ne : A.Nonempty) (hA_bdd : Bornology.IsBounded A) :
    Metric.hausdorffDist {x} A = sSup ((fun z ↦ ‖x - z‖) '' A) := by
  have hbdd : BddAbove ((fun z ↦ ‖x - z‖) '' A) := by
    obtain ⟨z₀, hz₀⟩ := hA_ne
    refine ⟨‖x - z₀‖ + Metric.diam A, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have htr : dist x z ≤ dist x z₀ + dist z₀ z := dist_triangle x z₀ z
    have hdiam : dist z₀ z ≤ Metric.diam A := Metric.dist_le_diam_of_mem hA_bdd hz₀ hz
    rw [← dist_eq_norm, ← dist_eq_norm]; linarith
  refine le_antisymm ?_ ?_
  · rw [Metric.hausdorffDist_comm]
    have hcsup_nonneg : 0 ≤ sSup ((fun z ↦ ‖x - z‖) '' A) := by
      obtain ⟨z₀, hz₀⟩ := hA_ne
      exact (norm_nonneg (x - z₀)).trans
        (le_csSup hbdd (mem_image_of_mem (fun z ↦ ‖x - z‖) hz₀))
    refine hausdorffDist_singleton_right_le_of_forall_dist_le hA_ne hcsup_nonneg (fun z hz ↦ ?_)
    rw [dist_comm, dist_eq_norm]
    exact le_csSup hbdd (mem_image_of_mem (fun z ↦ ‖x - z‖) hz)
  · refine csSup_le (hA_ne.image (fun z ↦ ‖x - z‖)) ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [← dist_eq_norm, dist_comm, Metric.hausdorffDist_comm]
    have hfin : Metric.hausdorffEDist A {x} ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne (singleton_nonempty x)
        hA_bdd isBounded_singleton
    exact dist_le_hausdorffDist_singleton_right hz hfin

end HausdorffNormFormula

/-! ### Repaired Theorem 3.8 via Asymptotic Centers on Weakly Compact Convex Sets -/

section RepairedTheorem38

private noncomputable def asympRadius {E : Type*} [SeminormedAddCommGroup E]
    (x_seq : ℕ → E) (y : E) : ℝ :=
  Filter.limsup (fun n ↦ ‖x_seq n - y‖) Filter.atTop

private lemma isBoundedUnder_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    {x_seq : ℕ → E} (hbdd : Bornology.IsBounded (Set.range x_seq)) (y : E) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ ‖x_seq n - y‖) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall y |>.mp hbdd
  refine ⟨max R 0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  have hn : dist (x_seq n) y ≤ R := Metric.mem_closedBall.mp (hR ⟨n, rfl⟩)
  rw [dist_eq_norm] at hn
  exact hn.trans (le_max_left R 0)

private lemma isCoboundedUnder_norm_sub {E : Type*} [SeminormedAddCommGroup E]
    (x_seq : ℕ → E) (y : E) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ ‖x_seq n - y‖) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ norm_nonneg _

private lemma asympRadius_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {x_seq : ℕ → E} (hbdd : Bornology.IsBounded (Set.range x_seq)) (y : E) :
    0 ≤ asympRadius x_seq y :=
  Filter.le_limsup_of_le (isBoundedUnder_norm_sub hbdd y)
    fun _ hb ↦ (norm_nonneg _).trans (Filter.Eventually.exists hb).choose_spec

private lemma asympRadius_le_of_eventually {E : Type*} [SeminormedAddCommGroup E]
    {x_seq : ℕ → E} {y : E} {M : ℝ} (h : ∀ᶠ n in Filter.atTop, ‖x_seq n - y‖ ≤ M) :
    asympRadius x_seq y ≤ M :=
  Filter.limsup_le_of_le (isCoboundedUnder_norm_sub x_seq y) h

private lemma eventually_norm_sub_lt_of_asympRadius_lt {E : Type*} [SeminormedAddCommGroup E]
    {x_seq : ℕ → E} (hbdd : Bornology.IsBounded (Set.range x_seq)) {y : E} {M : ℝ}
    (h : asympRadius x_seq y < M) :
    ∀ᶠ n in Filter.atTop, ‖x_seq n - y‖ < M :=
  Filter.eventually_lt_of_limsup_lt h (isBoundedUnder_norm_sub hbdd y)

private lemma asympRadius_lipschitz {E : Type*} [SeminormedAddCommGroup E]
    {x_seq : ℕ → E} (hbdd : Bornology.IsBounded (Set.range x_seq)) (y z : E) :
    |asympRadius x_seq y - asympRadius x_seq z| ≤ ‖y - z‖ := by
  have hle (u v : E) : asympRadius x_seq u ≤ asympRadius x_seq v + ‖u - v‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := eventually_norm_sub_lt_of_asympRadius_lt hbdd
      (lt_add_of_pos_right (asympRadius x_seq v) hε)
    refine asympRadius_le_of_eventually ?_
    filter_upwards [hev] with n hn
    have htri : ‖x_seq n - u‖ ≤ ‖x_seq n - v‖ + ‖u - v‖ := by
      calc ‖x_seq n - u‖ = ‖(x_seq n - v) + (v - u)‖ := by abel_nf
        _ ≤ ‖x_seq n - v‖ + ‖v - u‖ := norm_add_le _ _
        _ = ‖x_seq n - v‖ + ‖u - v‖ := by rw [norm_sub_rev v u]
    linarith
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle y z], by rw [norm_sub_rev]; linarith [hle z y]⟩

private lemma existsUnique_asympCenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x_seq : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range x_seq)) :
    ∃! x_star ∈ S, ∀ y ∈ S, asympRadius x_seq x_star ≤ asympRadius x_seq y := by
  let r₀ : ℝ := sInf (asympRadius x_seq '' S)
  have hbdd_below : BddBelow (asympRadius x_seq '' S) :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact asympRadius_nonneg hbdd y⟩
  have hr₀_nonneg : 0 ≤ r₀ := Real.sInf_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ asympRadius_nonneg hbdd y
  have hr₀_le (y : E) (hy : y ∈ S) : r₀ ≤ asympRadius x_seq y :=
    csInf_le hbdd_below ⟨y, hy, rfl⟩
  have hmid_mem {u v : E} (hu : u ∈ S) (hv : v ∈ S) : ((2 : ℝ)⁻¹ • (u + v)) ∈ S := by
    rw [smul_add]
    exact hS_conv hu hv (by norm_num) (by norm_num) (by norm_num)
  have hcauchy_of_min {u v : E} (hu : u ∈ S) (hv : v ∈ S) {ε : ℝ} (hε : 0 < ε) :
      ∃ η > 0, asympRadius x_seq u < r₀ + η → asympRadius x_seq v < r₀ + η → ‖u - v‖ < ε := by
    by_cases hr0 : r₀ = 0
    · refine ⟨ε / 2, half_pos hε, fun hru hrv ↦ ?_⟩
      have h1 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hru
      have h2 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hrv
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      have htri : ‖u - v‖ ≤ ‖x_seq n - u‖ + ‖x_seq n - v‖ := by
        calc ‖u - v‖ = ‖(x_seq n - v) - (x_seq n - u)‖ := by abel_nf
          _ ≤ ‖x_seq n - v‖ + ‖x_seq n - u‖ := norm_sub_le _ _
          _ = ‖x_seq n - u‖ + ‖x_seq n - v‖ := add_comm _ _
      linarith
    · have hr0_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nonneg (Ne.symm hr0)
      obtain ⟨δ, hδ_pos, hUC⟩ :=
        exists_forall_closed_ball_dist_add_le_two_sub (E := E) (ε := ε / (2 * r₀)) (by positivity)
      let η : ℝ := min r₀ (r₀ * (δ / 4))
      have hη_pos : 0 < η := lt_min hr0_pos (by positivity)
      refine ⟨η, hη_pos, fun hru hrv ↦ ?_⟩
      by_contra hge
      push Not at hge
      have hrη_pos : 0 < r₀ + η := by linarith
      have hrη_le : r₀ + η ≤ 2 * r₀ := by linarith [min_le_left r₀ (r₀ * (δ / 4))]
      have h1 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hru
      have h2 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hrv
      have hev_mid : ∀ᶠ n in Filter.atTop,
          ‖x_seq n - (2 : ℝ)⁻¹ • (u + v)‖ ≤ (1 - δ / 2) * (r₀ + η) := by
        filter_upwards [h1, h2] with n hn1 hn2
        let a : E := (r₀ + η)⁻¹ • (x_seq n - u)
        let b : E := (r₀ + η)⁻¹ • (x_seq n - v)
        have ha : ‖a‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos),
            inv_mul_le_iff₀ hrη_pos, mul_one]
          exact hn1.le
        have hb : ‖b‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos),
            inv_mul_le_iff₀ hrη_pos, mul_one]
          exact hn2.le
        have hab : ε / (2 * r₀) ≤ ‖a - b‖ := by
          have hsub : a - b = (r₀ + η)⁻¹ • (v - u) := by
            simp only [a, b, ← smul_sub]; congr 1; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos), norm_sub_rev,
            inv_mul_eq_div]
          calc ε / (2 * r₀) ≤ ε / (r₀ + η) :=
                div_le_div_of_nonneg_left hε.le hrη_pos hrη_le
            _ ≤ ‖u - v‖ / (r₀ + η) := div_le_div_of_nonneg_right hge hrη_pos.le
        have hsum := hUC ha hb hab
        have hmid_eq : x_seq n - (2 : ℝ)⁻¹ • (u + v) = ((r₀ + η) / 2) • (a + b) := by
          simp only [a, b, ← smul_add, smul_smul]
          have hcoeff : (r₀ + η) / 2 * (r₀ + η)⁻¹ = (2 : ℝ)⁻¹ := by
            field_simp [hrη_pos.ne']
          rw [hcoeff]
          module
        rw [hmid_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc (r₀ + η) / 2 * ‖a + b‖
            ≤ (r₀ + η) / 2 * (2 - δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (1 - δ / 2) * (r₀ + η) := by ring
      have hmid_le : r₀ ≤ (1 - δ / 2) * (r₀ + η) :=
        (hr₀_le _ (hmid_mem hu hv)).trans (asympRadius_le_of_eventually hev_mid)
      have hη_le : η ≤ r₀ * (δ / 4) := min_le_right _ _
      nlinarith
  have hex_seq : ∀ k : ℕ, ∃ y ∈ S, asympRadius x_seq y < r₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hS_ne.image (asympRadius x_seq))
      (lt_add_of_pos_right r₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨y, hy, hlt⟩
  choose y hy_mem hy_lt using hex_seq
  have hy_cauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_cases hr0 : r₀ = 0
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have h1 := eventually_norm_sub_lt_of_asympRadius_lt hbdd (hy_lt m)
      have h2 := eventually_norm_sub_lt_of_asympRadius_lt hbdd (hy_lt k)
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      rw [dist_eq_norm]
      have htri : ‖y m - y k‖ ≤ ‖x_seq n - y m‖ + ‖x_seq n - y k‖ := by
        calc ‖y m - y k‖ = ‖(x_seq n - y k) - (x_seq n - y m)‖ := by abel_nf
          _ ≤ ‖x_seq n - y k‖ + ‖x_seq n - y m‖ := norm_sub_le _ _
          _ = ‖x_seq n - y m‖ + ‖x_seq n - y k‖ := add_comm _ _
      linarith
    · have hr0_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nonneg (Ne.symm hr0)
      obtain ⟨δ, hδ_pos, hUC⟩ :=
        exists_forall_closed_ball_dist_add_le_two_sub (E := E) (ε := ε / (2 * r₀)) (by positivity)
      let η : ℝ := min r₀ (r₀ * (δ / 4))
      have hη_pos : 0 < η := lt_min hr0_pos (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη_pos
      refine ⟨N, fun m hm k hk ↦ ?_⟩
      have hm_lt : asympRadius x_seq (y m) < r₀ + η := by
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith [hy_lt m]
      have hk_lt : asympRadius x_seq (y k) < r₀ + η := by
        have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        linarith [hy_lt k]
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      have hrη_pos : 0 < r₀ + η := by linarith
      have hrη_le : r₀ + η ≤ 2 * r₀ := by linarith [min_le_left r₀ (r₀ * (δ / 4))]
      have h1 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hm_lt
      have h2 := eventually_norm_sub_lt_of_asympRadius_lt hbdd hk_lt
      have hev_mid : ∀ᶠ n in Filter.atTop,
          ‖x_seq n - (2 : ℝ)⁻¹ • (y m + y k)‖ ≤ (1 - δ / 2) * (r₀ + η) := by
        filter_upwards [h1, h2] with n hn1 hn2
        let a : E := (r₀ + η)⁻¹ • (x_seq n - y m)
        let b : E := (r₀ + η)⁻¹ • (x_seq n - y k)
        have ha : ‖a‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos),
            inv_mul_le_iff₀ hrη_pos, mul_one]
          exact hn1.le
        have hb : ‖b‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos),
            inv_mul_le_iff₀ hrη_pos, mul_one]
          exact hn2.le
        have hab : ε / (2 * r₀) ≤ ‖a - b‖ := by
          have hsub : a - b = (r₀ + η)⁻¹ • (y k - y m) := by
            simp only [a, b, ← smul_sub]; congr 1; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrη_pos), norm_sub_rev,
            inv_mul_eq_div]
          calc ε / (2 * r₀) ≤ ε / (r₀ + η) :=
                div_le_div_of_nonneg_left hε.le hrη_pos hrη_le
            _ ≤ ‖y m - y k‖ / (r₀ + η) := div_le_div_of_nonneg_right hge hrη_pos.le
        have hsum := hUC ha hb hab
        have hmid_eq : x_seq n - (2 : ℝ)⁻¹ • (y m + y k) = ((r₀ + η) / 2) • (a + b) := by
          simp only [a, b, ← smul_add, smul_smul]
          have hcoeff : (r₀ + η) / 2 * (r₀ + η)⁻¹ = (2 : ℝ)⁻¹ := by
            field_simp [hrη_pos.ne']
          rw [hcoeff]
          module
        rw [hmid_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        calc (r₀ + η) / 2 * ‖a + b‖
            ≤ (r₀ + η) / 2 * (2 - δ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (1 - δ / 2) * (r₀ + η) := by ring
      have hmid_le : r₀ ≤ (1 - δ / 2) * (r₀ + η) :=
        (hr₀_le _ (hmid_mem (hy_mem m) (hy_mem k))).trans (asympRadius_le_of_eventually hev_mid)
      have hη_le : η ≤ r₀ * (δ / 4) := min_le_right _ _
      nlinarith
  obtain ⟨x_star, hx_tend⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hx_mem : x_star ∈ S := hS_closed.mem_of_tendsto hx_tend (Filter.Eventually.of_forall hy_mem)
  have hx_eq : asympRadius x_seq x_star = r₀ := by
    refine le_antisymm ?_ (hr₀_le x_star hx_mem)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hx_tend) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    let k : ℕ := max N₁ N₂
    have hk1 : ‖y k - x_star‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN₁ k (le_max_left _ _)
    have hk2 : 1 / ((k : ℝ) + 1) < ε / 2 :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_right N₁ N₂) 1)).trans_lt hN₂
    have hlip := asympRadius_lipschitz hbdd x_star (y k)
    rw [norm_sub_rev] at hlip
    linarith [abs_sub_le_iff.mp hlip |>.1, hy_lt k]
  refine ⟨x_star, ⟨hx_mem, fun z hz ↦ hx_eq ▸ hr₀_le z hz⟩, fun z ⟨hz_mem, hz_min⟩ ↦ ?_⟩
  have hz_eq : asympRadius x_seq z = r₀ :=
    le_antisymm ((hz_min x_star hx_mem).trans_eq hx_eq) (hr₀_le z hz_mem)
  by_contra hne
  have hpos : 0 < ‖z - x_star‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨η, hη_pos, hlt⟩ := hcauchy_of_min hz_mem hx_mem hpos
  exact lt_irrefl _ (hlt (by linarith) (by linarith))

private lemma asympRadius_le_of_mem_nonexpansive {E : Type*} [NormedAddCommGroup E]
    {T : E → Set E} (hT : IsNonemptyValued T)
    (hnonexp : ∀ x y : E, Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal ‖x - y‖)
    {x_seq : ℕ → E} (hbdd : Bornology.IsBounded (Set.range x_seq))
    (hlim : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist {x_seq n} (T (x_seq n)))
      Filter.atTop (nhds 0))
    {y w : E} (hw : w ∈ T y) :
    asympRadius x_seq w ≤ asympRadius x_seq y := by
  have hfin_seq : ∀ᶠ n in Filter.atTop,
      Metric.hausdorffEDist {x_seq n} (T (x_seq n)) ≠ ⊤ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with n hn
    exact ne_top_of_lt (hn.trans ENNReal.one_lt_top)
  have hlim_dist : Filter.Tendsto (fun n ↦ Metric.hausdorffDist {x_seq n} (T (x_seq n)))
      Filter.atTop (nhds 0) :=
    (Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero hfin_seq).mp hlim
  have hstep : ∀ᶠ n in Filter.atTop,
      ‖x_seq n - w‖ ≤ ‖x_seq n - y‖ + Metric.hausdorffDist {x_seq n} (T (x_seq n)) := by
    filter_upwards [hfin_seq] with n hfin_n
    have hne_n : (T (x_seq n)).Nonempty := hT.nonempty (x_seq n)
    have hinf_le : Metric.infDist w (T (x_seq n)) ≤ ‖x_seq n - y‖ := by
      have hfin_Ty : Metric.hausdorffEDist (T y) (T (x_seq n)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hnonexp y (x_seq n))
      have h1 := infDist_le_hausdorffDist_of_mem hw hfin_Ty
      have h2 : Metric.hausdorffDist (T y) (T (x_seq n)) ≤ ‖y - x_seq n‖ := by
        rw [Metric.hausdorffDist]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hnonexp y (x_seq n))).trans
          (by rw [ENNReal.toReal_ofReal (norm_nonneg _)])
      rw [norm_sub_rev] at h2
      exact h1.trans h2
    have hsub_le : ‖x_seq n - w‖ - Metric.hausdorffDist {x_seq n} (T (x_seq n)) ≤
        Metric.infDist w (T (x_seq n)) := by
      rw [Metric.le_infDist hne_n]
      intro z hz
      have hxz : dist (x_seq n) z ≤ Metric.hausdorffDist {x_seq n} (T (x_seq n)) := by
        rw [dist_comm, Metric.hausdorffDist_comm]
        exact dist_le_hausdorffDist_singleton_right hz
          (Metric.hausdorffEDist_comm (s := T (x_seq n)) (t := {x_seq n}) ▸ hfin_n)
      have htri : dist (x_seq n) w ≤ dist (x_seq n) z + dist z w := dist_triangle _ _ _
      rw [dist_eq_norm] at htri
      rw [dist_comm w z]
      linarith
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_y := eventually_norm_sub_lt_of_asympRadius_lt hbdd
    (lt_add_of_pos_right (asympRadius x_seq y) (half_pos hε))
  have hev_H := hlim_dist.eventually (gt_mem_nhds (half_pos hε))
  refine asympRadius_le_of_eventually ?_
  filter_upwards [hstep, hev_y, hev_H] with n hn1 hn2 hn3
  linarith

/-- Repaired Theorem 3.8 (Espínola–Hosseini–Nourouzi 2015, `main.tex` lines 552–558) for a
non-expansive multivalued operator on a real Banach space $E$ with characteristic of convexity
$\varepsilon_0(E) = 0$ (equivalently, uniformly convex) and an approximate endpoint sequence
$(x_n)$ lying in a weakly compact subset $C \subseteq E$: $\mathrm{SFix}(T) \ne \emptyset$. -/
theorem espinola_hosseini_nourouzi_strictFixedPoints_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hε₀ : characteristicOfConvexity E = 0)
    {C : Set E} (hC_wcompact : IsCompact (toWeakSpace ℝ E '' C)) {T : E → Set E}
    (hT : IsNonemptyValued T)
    (hnonexp : ∀ x y : E, Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal ‖x - y‖)
    {x_seq : ℕ → E} (hx_mem : ∀ n : ℕ, x_seq n ∈ C)
    (hlim : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist {x_seq n} (T (x_seq n)))
      Filter.atTop (nhds 0)) :
    (Function.strictMultivaluedFixedPoints T).Nonempty := by
  have : UniformConvexSpace E :=
    (uniformConvexSpace_iff_characteristicOfConvexity_eq_zero E).mpr hε₀
  have hC_bdd : Bornology.IsBounded C := by
    have hpre := hC_wcompact.isBounded_toWeakSpace_preimage
    rwa [Set.preimage_image_eq C (toWeakSpace ℝ E).injective] at hpre
  have hbdd : Bornology.IsBounded (Set.range x_seq) :=
    hC_bdd.subset (Set.range_subset_iff.mpr hx_mem)
  obtain ⟨x_star, ⟨-, hx_min⟩, hx_uniq⟩ :=
    existsUnique_asympCenter (Set.univ_nonempty (α := E)) isClosed_univ convex_univ hbdd
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_⟩
  rcases hT.nonempty x_star with ⟨w₀, hw₀⟩
  have hall (w : E) (hw : w ∈ T x_star) : w = x_star :=
    hx_uniq w ⟨trivial, fun y _ ↦
      (asympRadius_le_of_mem_nonexpansive hT hnonexp hbdd hlim hw).trans (hx_min y trivial)⟩
  exact Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr (hall w hw))
    (singleton_subset_iff.mpr (hall w₀ hw₀ ▸ hw₀))

/-- Invariant-subset version of repaired Theorem 3.8 (`main.tex` lines 552–558): if $C \subseteq E$
is nonempty, weakly compact, and convex, $T$ maps $C$ into subsets of $C$, $\varepsilon_0(E) = 0$,
and $(x_n)$ is a sequence in $C$ with $H_e(\{x_n\}, T(x_n)) \to 0$, then
$(\mathrm{SFix}(T) \cap C) \ne \emptyset$. -/
theorem espinola_hosseini_nourouzi_strictFixedPoints_inter_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hε₀ : characteristicOfConvexity E = 0)
    {C : Set E} (hC_ne : C.Nonempty) (hC_wcompact : IsCompact (toWeakSpace ℝ E '' C))
    (hC_convex : Convex ℝ C) {T : E → Set E} (hT : IsNonemptyValued T)
    (hTC : ∀ x ∈ C, T x ⊆ C)
    (hnonexp : ∀ x y : E, Metric.hausdorffEDist (T x) (T y) ≤ ENNReal.ofReal ‖x - y‖)
    {x_seq : ℕ → E} (hx_mem : ∀ n : ℕ, x_seq n ∈ C)
    (hlim : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist {x_seq n} (T (x_seq n)))
      Filter.atTop (nhds 0)) :
    (Function.strictMultivaluedFixedPoints T ∩ C).Nonempty := by
  have : UniformConvexSpace E :=
    (uniformConvexSpace_iff_characteristicOfConvexity_eq_zero E).mpr hε₀
  have hC_bdd : Bornology.IsBounded C := by
    have hpre := hC_wcompact.isBounded_toWeakSpace_preimage
    rwa [Set.preimage_image_eq C (toWeakSpace ℝ E).injective] at hpre
  have hC_closed : IsClosed C := by
    have hcl_w : IsClosed (toWeakSpace ℝ E '' C) := hC_wcompact.isClosed
    have hpre := hcl_w.preimage (toWeakSpaceCLM ℝ E).continuous
    have heq : (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' C) = C := by
      ext x
      simp [toWeakSpaceCLM_eq_toWeakSpace]
    rwa [heq] at hpre
  have hbdd : Bornology.IsBounded (Set.range x_seq) :=
    hC_bdd.subset (Set.range_subset_iff.mpr hx_mem)
  obtain ⟨x_star, ⟨hx_C, hx_min⟩, hx_uniq⟩ :=
    existsUnique_asympCenter hC_ne hC_closed hC_convex hbdd
  refine ⟨x_star, Function.mem_strictMultivaluedFixedPoints.mpr ?_, hx_C⟩
  rcases hT.nonempty x_star with ⟨w₀, hw₀⟩
  have hall (w : E) (hw : w ∈ T x_star) : w = x_star :=
    hx_uniq w ⟨hTC x_star hx_C hw, fun y hy ↦
      (asympRadius_le_of_mem_nonexpansive hT hnonexp hbdd hlim hw).trans (hx_min y hy)⟩
  exact Subset.antisymm (fun w hw ↦ mem_singleton_iff.mpr (hall w hw))
    (singleton_subset_iff.mpr (hall w₀ hw₀ ▸ hw₀))

end RepairedTheorem38

/-! ### Counterexample 1: Unconstrained Sequence $(x_n)$ on $\mathbb{R}$ -/

section UnconstrainedCounterexample

/-- Single-valued step function $f(x) = \max(x, 0) + \frac{1}{\max(x, 0) + 1}$ on $\mathbb{R}$ for
the unconstrained-sequence counterexample to Theorem 3.8 (`main.tex` lines 552–558). -/
noncomputable def espinolaUnconstrainedStep (x : ℝ) : ℝ :=
  max x 0 + 1 / (max x 0 + 1)

/-- Singleton-valued non-expansive operator $T(x) = \{f(x)\}$ on $\mathbb{R}$ with
$\mathrm{SFix}(T) = \emptyset$ and $\sup_{z \in T(n)} |n - z| = \frac{1}{n + 1} \to 0$. -/
noncomputable def espinolaUnconstrainedMap (x : ℝ) : Set ℝ :=
  {espinolaUnconstrainedStep x}

private lemma espinolaUnconstrainedStep_gt_self (x : ℝ) :
    x < espinolaUnconstrainedStep x := by
  unfold espinolaUnconstrainedStep
  have hm : 0 ≤ max x 0 := le_max_right x 0
  have hpos : 0 < 1 / (max x 0 + 1) := by positivity
  linarith [le_max_left x 0]

private lemma espinolaUnconstrainedStep_nonexpansive (x y : ℝ) :
    |espinolaUnconstrainedStep x - espinolaUnconstrainedStep y| ≤ |x - y| := by
  unfold espinolaUnconstrainedStep
  set a : ℝ := max x 0
  set b : ℝ := max y 0
  have ha : 0 ≤ a := le_max_right x 0
  have hb : 0 ≤ b := le_max_right y 0
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hab1 : 1 ≤ (a + 1) * (b + 1) := by nlinarith
  have hinv_pos : 0 < 1 / ((a + 1) * (b + 1)) := by positivity
  have hinv_le : 1 / ((a + 1) * (b + 1)) ≤ 1 := div_le_one_of_le₀ hab1 (by positivity)
  have hfactor :
      (a + 1 / (a + 1)) - (b + 1 / (b + 1)) =
        (a - b) * (1 - 1 / ((a + 1) * (b + 1))) := by field_simp; ring
  have hc_nonneg : 0 ≤ 1 - 1 / ((a + 1) * (b + 1)) := by linarith
  have hc_le_one : 1 - 1 / ((a + 1) * (b + 1)) ≤ 1 := by linarith
  have hab_le : |a - b| ≤ |x - y| := by
    rw [abs_sub_le_iff]
    refine ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left y 0, le_abs_self (x - y)])
        (by linarith [le_max_right y 0, abs_nonneg (x - y)])),
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left x 0, neg_le_abs (x - y)])
        (by linarith [le_max_right x 0, abs_nonneg (x - y)]))⟩
  calc
    |(a + 1 / (a + 1)) - (b + 1 / (b + 1))|
      = |a - b| * (1 - 1 / ((a + 1) * (b + 1))) := by
      rw [hfactor, abs_mul, abs_of_nonneg hc_nonneg]
    _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hc_le_one (abs_nonneg (a - b))
    _ ≤ |x - y| := by linarith

/-- Counterexample 1 to Theorem 3.8 (`main.tex` lines 552–558) when the sequence $(x_n)$ is not
constrained to $C$: on the Banach space $X = \mathbb{R}$ ($\varepsilon_0(\mathbb{R}) = 0 \le 1$)
with nonempty weakly compact convex $C = [0, 1]$, `espinolaUnconstrainedMap` is non-expansive and
$x_n = n$ satisfies $\sup_{z \in T(x_n)} |x_n - z| = \frac{1}{n + 1} \to 0$, yet
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \emptyset$. -/
theorem espinola_hosseini_nourouzi_counterexample_unconstrained_seq :
    let C : Set ℝ := Set.Icc 0 1
    let T : ℝ → Set ℝ := espinolaUnconstrainedMap
    let x_seq : ℕ → ℝ := fun n ↦ (n : ℝ)
    characteristicOfConvexity ℝ ≤ 1 ∧
    C.Nonempty ∧ IsCompact (toWeakSpace ℝ ℝ '' C) ∧ Convex ℝ C ∧
    IsNonemptyBoundedValued T ∧
    (∀ x y : ℝ, Metric.hausdorffDist (T x) (T y) ≤ ‖x - y‖) ∧
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist {x_seq n} (T (x_seq n)))
      Filter.atTop (nhds 0) ∧
    Function.strictMultivaluedFixedPoints T = ∅ ∧
    Function.multivaluedFixedPoints T = ∅ := by
  dsimp only
  have hC_wcompact : IsCompact (toWeakSpace ℝ ℝ '' Set.Icc (0 : ℝ) 1) := by
    have heq : toWeakSpace ℝ ℝ '' Set.Icc (0 : ℝ) 1 = toWeakSpaceCLM ℝ ℝ '' Set.Icc (0 : ℝ) 1 := by
      ext z; simp [toWeakSpaceCLM_eq_toWeakSpace]
    rw [heq]
    exact isCompact_Icc.image (toWeakSpaceCLM ℝ ℝ).continuous
  refine ⟨by rw [characteristicOfConvexity_real]; norm_num,
    nonempty_Icc.mpr zero_le_one, hC_wcompact,
    convex_Icc 0 1,
    isNonemptyBoundedValued_iff.mpr fun _ ↦ ⟨singleton_nonempty _, isBounded_singleton⟩,
    fun x y ↦ ?_, ?_, ?_, ?_⟩
  · simp only [espinolaUnconstrainedMap, Metric.hausdorffDist_singleton, Real.dist_eq,
      Real.norm_eq_abs]
    exact espinolaUnconstrainedStep_nonexpansive x y
  · have hdist (n : ℕ) :
        Metric.hausdorffDist {(n : ℝ)} (espinolaUnconstrainedMap (n : ℝ)) =
          1 / ((n : ℝ) + 1) := by
      simp only [espinolaUnconstrainedMap, Metric.hausdorffDist_singleton, Real.dist_eq,
        espinolaUnconstrainedStep, max_eq_left (Nat.cast_nonneg n)]
      have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      rw [show (n : ℝ) - ((n : ℝ) + 1 / ((n : ℝ) + 1)) = -(1 / ((n : ℝ) + 1)) by ring,
        abs_neg, abs_of_nonneg hpos]
    simp_rw [hdist]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · change Function.strictMultivaluedFixedPoints (fun x ↦ {espinolaUnconstrainedStep x}) = ∅
    rw [Function.strictMultivaluedFixedPoints_singleton, eq_empty_iff_forall_notMem]
    exact fun x hx ↦ ne_of_gt (espinolaUnconstrainedStep_gt_self x) hx
  · change Function.multivaluedFixedPoints (fun x ↦ {espinolaUnconstrainedStep x}) = ∅
    rw [Function.multivaluedFixedPoints_singleton, eq_empty_iff_forall_notMem]
    exact fun x hx ↦ ne_of_gt (espinolaUnconstrainedStep_gt_self x) hx

end UnconstrainedCounterexample

end Papers.arxiv_2503_00207
