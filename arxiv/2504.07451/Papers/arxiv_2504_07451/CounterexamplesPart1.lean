module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2504_07451.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Counterexamples (Part 1)

This module formalizes the boundary-case and non-$T_1$ counterexamples together with the first six
separating counterexamples from Jacob Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity
conditions weaker than lower semi-continuity"* (`arXiv:2504.07451v1`).

Specifically, we formalize:
- **Non-$T_1$ trivial-net counterexample (`IndiscreteBool`, `erratum1Fun`)**: a two-point
  indiscrete (hence first-countable, non-$T_1$) space on which `erratum1Fun` is `PLC`, `SDSC`, and
  non-trivial `DSC`, yet fails `DSC` at `⟨true⟩` via the singleton net `fun _ : Unit ↦ ⟨false⟩`.
- **Constant $+\infty$ boundary counterexample (`erratum2Fun`)**: the constant function
  `fun _ : ℝ ↦ ⊤`, which is `RGI`, `SM`, `LSCA`, and `ISLSC`, yet fails `BLSCA`, `BSLSCA`,
  `UBLSCA`, and `UBSLSCA` because the open interval $(\inf_{\mathbb{R}} f, \infty]$ is empty.
- **Separating counterexamples**:
  1. `SLSC ⇏ TWLC` via `cex1Fun` on `(0, 1)` with the countable complement topology
     (`CocountableUnitInterval`).
  2. `WLC ⇏ STLC` and `WLC ⇏ ISLSC` via the indicator `cex2Fun` of $[0, \infty)$ on $\mathbb{R}$.
  3. `LQC ⇏ SWLC` via the piecewise-linear function `cex3Fun` on $[-1, 2]$.
  4. `LPC ⇏ SLSC` via `cex4Fun` on $(0, 1]$, together with Morgan and Scalzo's two-variable
     example `cex4MorganFun` on $[1, 3]^2$.
  5. `LM ⇏ STWLC` via `cex5Fun` on the non-first-countable quotient space
     $(\mathbb{R} \times \mathbb{N}) / (\{0\} \times \mathbb{N})$.
  6. `UBLSCA ⇏ SDSC` via `cex6Fun` on $[-1, 1]$.

## Main declarations

- `IndiscreteBool`, `erratum1Fun`, `isPLC_erratum1Fun`, `isSDSC_erratum1Fun`,
  `isNonTrivDSC_erratum1Fun`, `not_isDSCAt_erratum1Fun`, `not_isDSC_erratum1Fun`.
- `erratum2Fun`, `isRGI_erratum2Fun`, `isSM_erratum2Fun`, `isLSCA_erratum2Fun`,
  `isISLSC_erratum2Fun`, `not_isBLSCAAt_erratum2Fun`, `not_isBSLSCAAt_erratum2Fun`,
  `not_isUBLSCA_erratum2Fun`, `not_isUBSLSCA_erratum2Fun`.
- `CocountableUnitInterval`, `cex1Fun`, `cex1Fun_bounded`, `isSLSC_cex1Fun`,
  `not_isTWLCAt_cex1Fun`, `not_isTWLC_cex1Fun`.
- `cex2Fun`, `cex2Fun_bounded`, `isWLC_cex2Fun`, `not_isSTLCAt_cex2Fun`, `not_isSTLC_cex2Fun`,
  `not_isISLSCAt_cex2Fun`, `not_isISLSC_cex2Fun`.
- `cex3Fun`, `cex3Fun_bounded`, `isLQC_cex3Fun`, `not_isSWLCAt_cex3Fun`, `not_isSWLC_cex3Fun`.
- `cex4Fun`, `cex4Fun_bounded`, `isLPC_cex4Fun`, `not_isSLSCAt_cex4Fun`, `not_isSLSC_cex4Fun`,
  `cex4MorganFun`, `cex4MorganFun_bounded`, `isLPC_cex4MorganFun`, `not_isLSCAt_cex4MorganFun`,
  `not_isLSC_cex4MorganFun`.
- `cex5Rel`, `cex5Setoid`, `cex5Fun`, `cex5Fun_bounded`, `isLM_cex5Fun`,
  `not_isSTWLCAt_cex5Fun`, `not_isSTWLC_cex5Fun`.
- `cex6Fun`, `cex6Fun_bounded`, `isUBLSCA_cex6Fun`, `not_isSDSCAt_cex6Fun`, `not_isSDSC_cex6Fun`.

## Formalization Notes

- On non-$T_1$ spaces, a net indexed by a preorder with a maximal element (such as `Unit`) can
  converge to a point different from its terminal value, so `SDSC + N₁ ⇒ DSC` and `PLC ⇒ DSC` hold
  for non-trivial directed preorders (`IsNonTrivDSC`) but fail in general (`erratum1Fun`).
- For $f \equiv +\infty$ on a nonempty domain, $(\inf f, \infty]$ is empty, so `RGI`, `SM`, `LSCA`,
  and `ISLSC` do not imply `BLSCA`, `BSLSCA`, `UBLSCA`, or `UBSLSCA` without a properness
  assumption (`erratum2Fun`).
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

private theorem tendsto_one_div_add_nat_nhds_zero (k : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + k)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem tendsto_coe_ereal_of_tendsto {α : Type*} {F : Filter α} {g : α → ℝ} {r : ℝ}
    (hg : Tendsto g F (𝓝 r)) :
    Tendsto (fun a ↦ (g a : EReal)) F (𝓝 (r : EReal)) :=
  continuous_coe_real_ereal.continuousAt.tendsto.comp hg

private theorem continuousAt_coe_ereal {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X}
    (hg : ContinuousAt g x) :
    ContinuousAt (fun z ↦ (g z : EReal)) x :=
  continuous_coe_real_ereal.continuousAt.tendsto.comp hg

private theorem ereal_coe_neg_one : ((-1 : ℝ) : EReal) = -1 := by
  rw [EReal.coe_neg, EReal.coe_one]

private theorem ereal_coe_nat (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℝ) : EReal) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat, EReal.coe_natCast, Nat.cast_ofNat]

private theorem ereal_coe_neg_nat (n : ℕ) [n.AtLeastTwo] :
    ((-OfNat.ofNat n : ℝ) : EReal) = -OfNat.ofNat n := by
  rw [EReal.coe_neg, ereal_coe_nat]

private theorem ereal_coe_le_coe_of_le (a b : ℝ) {x y : EReal}
    (hx : (a : EReal) = x) (hy : (b : EReal) = y) (hab : a ≤ b) : x ≤ y := by
  rw [← hx, ← hy]
  exact EReal.coe_le_coe_iff.mpr hab

private theorem ereal_coe_lt_coe_of_lt (a b : ℝ) {x y : EReal}
    (hx : (a : EReal) = x) (hy : (b : EReal) = y) (hab : a < b) : x < y := by
  rw [← hx, ← hy]
  exact EReal.coe_lt_coe_iff.mpr hab

private theorem isLSCAt_of_continuousAt {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (hf : ContinuousAt f x) :
    IsLSCAt f x := by
  rw [isLSCAt_iff_lowerSemicontinuousAt]
  exact hf.lowerSemicontinuousAt

private theorem isLMAt_of_continuousAt {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    (hf : ContinuousAt f x) :
    IsLMAt f x := by
  rw [isLMAt_def]
  intro u hu hanti n
  exact le_of_tendsto (hf.tendsto.comp hu) ((eventually_ge_atTop n).mono fun _ hm ↦ hanti hm)

/-! ### 1. Non-$T_1$ Trivial-Net Counterexample (`SDSC + N₁ ⇏ DSC`, `PLC ⇏ DSC`) -/

section Erratum1

/-- Two-point space equipped with the indiscrete topology (`⊤`), which is first-countable and
non-$T_1$. -/
@[ext]
structure IndiscreteBool where
  /-- Underlying Boolean coordinate. -/
  val : Bool

instance : TopologicalSpace IndiscreteBool := ⊤

instance : FirstCountableTopology IndiscreteBool := by
  refine ⟨fun x ↦ ?_⟩
  rw [nhds_top]
  exact Filter.isCountablyGenerated_top

/-- First-countability of `IndiscreteBool` as an explicit theorem. -/
theorem firstCountableTopology_indiscreteBool : FirstCountableTopology IndiscreteBool :=
  inferInstance

/-- Indicator function `IndiscreteBool → EReal` sending `⟨true⟩` to `1` and `⟨false⟩` to `0`. -/
noncomputable def erratum1Fun (b : IndiscreteBool) : EReal :=
  if b.val then 1 else 0

/-- Definitional unfolding of `erratum1Fun`. -/
theorem erratum1Fun_def (b : IndiscreteBool) :
    erratum1Fun b = if b.val then 1 else 0 := rfl

/-- Evaluation of `erratum1Fun` at `⟨true⟩`. -/
@[simp]
theorem erratum1Fun_true : erratum1Fun ⟨true⟩ = 1 := rfl

/-- Evaluation of `erratum1Fun` at `⟨false⟩`. -/
@[simp]
theorem erratum1Fun_false : erratum1Fun ⟨false⟩ = 0 := rfl

private theorem erratum1Fun_eq_zero_or_one (b : IndiscreteBool) :
    erratum1Fun b = 0 ∨ erratum1Fun b = 1 := by
  cases b with
  | mk v => cases v <;> simp [erratum1Fun_def]

/-- Boundedness of `erratum1Fun` between `0` and `1`. -/
theorem erratum1Fun_bounded (b : IndiscreteBool) :
    0 ≤ erratum1Fun b ∧ erratum1Fun b ≤ 1 := by
  rcases erratum1Fun_eq_zero_or_one b with h | h <;> rw [h] <;> norm_num

private theorem not_strictAnti_erratum1Fun {I : Type*} [Preorder I] (u : I → IndiscreteBool)
    (a b c : I) (hab : a < b) (hbc : b < c) :
    ¬ StrictAnti (erratum1Fun ∘ u) := by
  intro hstrict
  have h1 : erratum1Fun (u b) < erratum1Fun (u a) := hstrict hab
  have h2 : erratum1Fun (u c) < erratum1Fun (u b) := hstrict hbc
  rcases erratum1Fun_eq_zero_or_one (u a) with h | h <;> rw [h] at h1 <;>
    rcases erratum1Fun_eq_zero_or_one (u b) with h' | h' <;> rw [h'] at h1 h2 <;>
    rcases erratum1Fun_eq_zero_or_one (u c) with h'' | h'' <;> rw [h''] at h2 <;>
    first
    | exact absurd h1 (lt_irrefl _)
    | exact absurd h1 (not_lt.mpr zero_le_one)
    | exact absurd h2 (lt_irrefl _)
    | exact absurd h2 (not_lt.mpr zero_le_one)

/-- `erratum1Fun` is partially lower continuous (`PLC`), as its only strict inequality `(0, 1)` is
a jump. -/
theorem isPLC_erratum1Fun : IsPLC erratum1Fun := by
  rw [isPLC_def]
  intro x
  rw [isPLCAt_def]
  intro y hy hnj
  refine False.elim (hnj ?_)
  rw [isJumpPoint_def]
  right
  rw [isJump_def]
  refine ⟨hy, ⟨y, rfl⟩, ⟨x, rfl⟩, ?_⟩
  rintro ⟨z, hzy, hzx⟩
  rcases erratum1Fun_eq_zero_or_one y with h | h <;> rw [h] at hy hzy <;>
    rcases erratum1Fun_eq_zero_or_one x with h' | h' <;> rw [h'] at hy hzx <;>
    rcases erratum1Fun_eq_zero_or_one z with h'' | h'' <;> rw [h''] at hzy hzx <;>
    first
    | exact absurd hy (lt_irrefl _)
    | exact absurd hy (not_lt.mpr zero_le_one)
    | exact absurd hzy (lt_irrefl _)
    | exact absurd hzx (lt_irrefl _)

/-- `erratum1Fun` is sequentially decreasing semi-continuous (`SDSC`) vacuously, as no sequence
in `{0, 1}` is strictly decreasing. -/
theorem isSDSC_erratum1Fun : IsSDSC erratum1Fun := by
  rw [isSDSC_def]
  intro x
  rw [isSDSCAt_def]
  intro u _ hstrict _ _
  exact False.elim (not_strictAnti_erratum1Fun u 0 1 2 zero_lt_one one_lt_two hstrict)

/-- `erratum1Fun` is non-trivial decreasing semi-continuous (`IsNonTrivDSC`). -/
theorem isNonTrivDSC_erratum1Fun : IsNonTrivDSC erratum1Fun := by
  rw [isNonTrivDSC_def]
  intro x
  rw [isNonTrivDSCAt_def]
  intro I _ _ hne hnt u _ hstrict _ _
  obtain ⟨α₀⟩ := hne
  obtain ⟨α₁, h01⟩ := hnt α₀
  obtain ⟨α₂, h12⟩ := hnt α₁
  exact False.elim (not_strictAnti_erratum1Fun u α₀ α₁ α₂ h01 h12 hstrict)

/-- `erratum1Fun` fails `DSC` at `⟨true⟩`, witnessed by the singleton net `fun _ : Unit ↦ ⟨false⟩`
converging to `⟨true⟩` in the indiscrete topology. -/
theorem not_isDSCAt_erratum1Fun : ¬ IsDSCAt erratum1Fun ⟨true⟩ := by
  rw [isDSCAt_def]
  intro h
  have hunit := @h Unit _ _ _ (fun _ : Unit ↦ ⟨false⟩)
    (by rw [nhds_top]; exact tendsto_top)
    (fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _))
    0 tendsto_const_nhds
  rw [erratum1Fun_true] at hunit
  exact absurd hunit (by norm_num)

/-- Global failure of `DSC` for `erratum1Fun`. -/
theorem not_isDSC_erratum1Fun : ¬ IsDSC erratum1Fun :=
  fun h ↦ not_isDSCAt_erratum1Fun (by rw [isDSC_def] at h; exact h ⟨true⟩)

end Erratum1

/-! ### 2. Constant $+\infty$ Boundary Counterexample (`BLSCA`, `BSLSCA`, `UBLSCA`, `UBSLSCA`) -/

section Erratum2

/-- Constant $+\infty$ function `ℝ → EReal`. -/
noncomputable def erratum2Fun : ℝ → EReal := fun _ ↦ ⊤

/-- Definitional unfolding of `erratum2Fun`. -/
theorem erratum2Fun_def (x : ℝ) : erratum2Fun x = ⊤ := rfl

private theorem iInf_erratum2Fun : (⨅ z : ℝ, erratum2Fun z) = ⊤ :=
  iInf_const

/-- `erratum2Fun` satisfies `RGI`. -/
theorem isRGI_erratum2Fun : IsRGI erratum2Fun := by
  rw [isRGI_def]
  intro x
  rw [isRGIAt_def]
  left
  rw [iInf_erratum2Fun]
  rfl

/-- `erratum2Fun` satisfies `SM`. -/
theorem isSM_erratum2Fun : IsSM erratum2Fun := by
  rw [isSM_def]
  intro x
  rw [isSMAt_def]
  intro I _ _ _ u _ _ α
  exact le_top

/-- `erratum2Fun` satisfies `LSCA`. -/
theorem isLSCA_erratum2Fun : IsLSCA erratum2Fun := by
  rw [isLSCA_def]
  intro x
  rw [isLSCAAt_iff_iInf]
  intro u _ _
  have htop : (⨅ n : ℕ, erratum2Fun (u n)) = ⊤ := iInf_const
  rw [htop]
  exact le_top

/-- `erratum2Fun` satisfies `ISLSC`. -/
theorem isISLSC_erratum2Fun : IsISLSC erratum2Fun := by
  rw [isISLSC_def]
  intro x
  rw [isISLSCAt_def]
  left
  rw [iInf_erratum2Fun]
  rfl

/-- `erratum2Fun` fails `BLSCA` at `0` because `(⨅ z, erratum2Fun z, ∞]` is empty. -/
theorem not_isBLSCAAt_erratum2Fun : ¬ IsBLSCAAt erratum2Fun 0 := by
  rw [isBLSCAAt_def]
  rintro ⟨a, ha, -⟩
  rw [iInf_erratum2Fun] at ha
  exact not_top_lt ha

/-- `erratum2Fun` fails global `BLSCA`. -/
theorem not_isBLSCA_erratum2Fun : ¬ IsBLSCA erratum2Fun :=
  fun h ↦ not_isBLSCAAt_erratum2Fun (by rw [isBLSCA_def] at h; exact h 0)

/-- `erratum2Fun` fails `BSLSCA` at `0` because `(⨅ z, erratum2Fun z, ∞]` is empty. -/
theorem not_isBSLSCAAt_erratum2Fun : ¬ IsBSLSCAAt erratum2Fun 0 := by
  rw [isBSLSCAAt_def]
  rintro ⟨a, ha, -⟩
  rw [iInf_erratum2Fun] at ha
  exact not_top_lt ha

/-- `erratum2Fun` fails global `BSLSCA`. -/
theorem not_isBSLSCA_erratum2Fun : ¬ IsBSLSCA erratum2Fun :=
  fun h ↦ not_isBSLSCAAt_erratum2Fun (by rw [isBSLSCA_def] at h; exact h 0)

/-- `erratum2Fun` fails `UBLSCA` because `(⨅ z, erratum2Fun z, ∞]` is empty. -/
theorem not_isUBLSCA_erratum2Fun : ¬ IsUBLSCA erratum2Fun := by
  rw [isUBLSCA_def]
  rintro ⟨a, ha, -⟩
  rw [iInf_erratum2Fun] at ha
  exact not_top_lt ha

/-- `erratum2Fun` fails `UBSLSCA` because `(⨅ z, erratum2Fun z, ∞]` is empty. -/
theorem not_isUBSLSCA_erratum2Fun : ¬ IsUBSLSCA erratum2Fun := by
  rw [isUBSLSCA_def]
  rintro ⟨a, ha, -⟩
  rw [iInf_erratum2Fun] at ha
  exact not_top_lt ha

end Erratum2

/-! ### 3. Counterexample 1: `SLSC ⇏ TWLC` -/

section Counterexample1

/-- The open unit interval `(0, 1)` equipped with the countable complement topology. -/
@[ext]
structure CocountableUnitInterval where
  /-- Underlying real coordinate in `(0, 1)`. -/
  val : ℝ
  /-- Membership witness in `Set.Ioo (0 : ℝ) 1`. -/
  property : val ∈ Set.Ioo (0 : ℝ) 1

instance : TopologicalSpace CocountableUnitInterval where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simpa only [compl_univ] using Set.countable_empty)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  isOpen_sUnion S hS := by
    by_cases hne : ⋃₀ S = ∅
    · exact Or.inl hne
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨s, hsS, hxs⟩ := Set.mem_sUnion.mp hx
      rcases hS s hsS with rfl | hsc
      · exact False.elim hxs
      · exact Or.inr (hsc.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS)))

/-- Characterization of open sets in `CocountableUnitInterval`. -/
theorem isOpen_cocountableUnitInterval_iff (U : Set CocountableUnitInterval) :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable := Iff.rfl

/-- Inclusion map `CocountableUnitInterval → EReal`. -/
noncomputable def cex1Fun (x : CocountableUnitInterval) : EReal :=
  (x.val : EReal)

/-- Definitional unfolding of `cex1Fun`. -/
theorem cex1Fun_def (x : CocountableUnitInterval) :
    cex1Fun x = (x.val : EReal) := rfl

/-- Boundedness of `cex1Fun` between `0` and `1`. -/
theorem cex1Fun_bounded (x : CocountableUnitInterval) :
    0 ≤ cex1Fun x ∧ cex1Fun x ≤ 1 := by
  rw [cex1Fun_def]
  exact ⟨EReal.coe_nonneg.mpr x.property.1.le, EReal.coe_le_coe_iff.mpr x.property.2.le⟩

/-- Every convergent sequence in `CocountableUnitInterval` is eventually constant. -/
theorem tendsto_cocountableUnitInterval_eventually_const
    {u : ℕ → CocountableUnitInterval} {x : CocountableUnitInterval}
    (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n = x := by
  let A : Set CocountableUnitInterval := (Set.range u) \ {x}
  have hA : A.Countable := (Set.countable_range u).mono Set.sdiff_subset
  have hU_open : IsOpen Aᶜ := by
    rw [isOpen_cocountableUnitInterval_iff]
    exact Or.inr (by simpa only [compl_compl] using hA)
  have hxU : x ∈ Aᶜ := fun ⟨_, hx⟩ ↦ hx rfl
  have hev : ∀ᶠ n in atTop, u n ∈ Aᶜ := hu (hU_open.mem_nhds hxU)
  refine hev.mono fun n hn ↦ by_contra fun hne ↦ hn ⟨⟨n, rfl⟩, hne⟩

/-- `cex1Fun` is sequentially lower semi-continuous (`SLSC`). -/
theorem isSLSC_cex1Fun : IsSLSC cex1Fun := by
  rw [isSLSC_def]
  intro x
  rw [isSLSCAt_def]
  intro u hu
  have hev : ∀ᶠ n in atTop, cex1Fun (u n) = cex1Fun x :=
    (tendsto_cocountableUnitInterval_eventually_const hu).mono fun n hn ↦ congrArg cex1Fun hn
  have hconv : Tendsto (cex1Fun ∘ u) atTop (𝓝 (cex1Fun x)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [hconv.liminf_eq]

/-- `cex1Fun` is not `TWLC` at `⟨1 / 2, _⟩` because every nonempty open neighborhood has countable
complement and thus meets `(0, y.val)`. -/
theorem not_isTWLCAt_cex1Fun : ¬ IsTWLCAt cex1Fun ⟨1 / 2, by norm_num⟩ := by
  rw [isTWLCAt_def]
  rintro ⟨y, U, hU, hyU⟩
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  rw [isOpen_cocountableUnitInterval_iff] at hVopen
  rcases hVopen with rfl | hVc
  · exact hxV
  · let φ : Set.Ioo (0 : ℝ) y.val → CocountableUnitInterval :=
      fun r ↦ ⟨r.1, r.2.1, r.2.2.trans y.property.2⟩
    have hφ_inj : Function.Injective φ :=
      fun a b hab ↦ Subtype.ext (congrArg CocountableUnitInterval.val hab)
    have hnot_sub : ¬ (Set.range φ ⊆ Vᶜ) := by
      intro hsub
      have hcnt_range : (Set.range φ).Countable := hVc.mono hsub
      have hle : Cardinal.mk (Set.range φ) ≤ Cardinal.aleph0 :=
        Cardinal.le_aleph0_iff_set_countable.mpr hcnt_range
      rw [← Cardinal.lift_id (Cardinal.mk (Set.range φ)),
        Cardinal.mk_range_eq_of_injective hφ_inj, Cardinal.lift_id,
        Cardinal.mk_Ioo_real y.property.1] at hle
      exact Cardinal.aleph0_lt_continuum.not_ge hle
    rw [Set.not_subset] at hnot_sub
    obtain ⟨z, ⟨⟨r, hr0, hry⟩, rfl⟩, hzVc⟩ := hnot_sub
    have hzU : (⟨r, hr0, hry.trans y.property.2⟩ : CocountableUnitInterval) ∈ U :=
      hVU (not_not.mp hzVc)
    have hinf_le : (⨅ w ∈ U, cex1Fun w) ≤ cex1Fun ⟨r, hr0, hry.trans y.property.2⟩ :=
      biInf_le cex1Fun hzU
    have hlt : cex1Fun ⟨r, hr0, hry.trans y.property.2⟩ < cex1Fun y := by
      rw [cex1Fun_def, cex1Fun_def, EReal.coe_lt_coe_iff]
      exact hry
    exact (hyU.trans hinf_le).not_gt hlt

/-- Global failure of `TWLC` for `cex1Fun`. -/
theorem not_isTWLC_cex1Fun : ¬ IsTWLC cex1Fun :=
  fun h ↦ not_isTWLCAt_cex1Fun (by rw [isTWLC_def] at h; exact h ⟨1 / 2, by norm_num⟩)

end Counterexample1

/-! ### 4. Counterexample 2: `WLC ⇏ STLC` and `WLC ⇏ ISLSC` -/

section Counterexample2

/-- Indicator function `ℝ → EReal` of `[0, ∞)`. -/
noncomputable def cex2Fun (x : ℝ) : EReal :=
  if x < 0 then 0 else 1

/-- Definitional unfolding of `cex2Fun`. -/
theorem cex2Fun_def (x : ℝ) :
    cex2Fun x = if x < 0 then 0 else 1 := rfl

/-- Boundedness of `cex2Fun` between `0` and `1`. -/
theorem cex2Fun_bounded (x : ℝ) :
    0 ≤ cex2Fun x ∧ cex2Fun x ≤ 1 := by
  rw [cex2Fun_def]
  split_ifs <;> norm_num

/-- Global infimum of `cex2Fun` is `0`. -/
theorem iInf_cex2Fun : (⨅ x : ℝ, cex2Fun x) = 0 := by
  refine le_antisymm ?_ (le_iInf fun x ↦ (cex2Fun_bounded x).1)
  calc
    (⨅ x : ℝ, cex2Fun x) ≤ cex2Fun (-1) := iInf_le cex2Fun (-1)
    _ = 0 := by rw [cex2Fun_def]; norm_num

/-- `cex2Fun` is weakly lower continuous (`WLC`). -/
theorem isWLC_cex2Fun : IsWLC cex2Fun := by
  rw [isWLC_def]
  intro x
  rw [isWLCAt_def]
  intro y hy
  have hy0 : y < 0 := by
    by_contra hny
    have hy1 : cex2Fun y = 1 := by rw [cex2Fun_def, ite_eq_right hny]
    rw [hy1] at hy
    exact hy.not_ge (cex2Fun_bounded x).2
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  have hy_eq : cex2Fun y = 0 := by rw [cex2Fun_def, ite_eq_left hy0]
  rw [hy_eq]
  exact le_iInf₂ fun z _ ↦ (cex2Fun_bounded z).1

private noncomputable def cex2Seq : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))

private theorem tendsto_cex2Seq : Tendsto cex2Seq atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0)
  simpa only [neg_zero] using (tendsto_one_div_add_nat_nhds_zero 1).neg

private theorem cex2Fun_cex2Seq (n : ℕ) : cex2Fun (cex2Seq n) = 0 := by
  rw [cex2Fun_def]
  have hneg : cex2Seq n < 0 := by
    rw [cex2Seq, neg_lt_zero]
    positivity
  exact ite_eq_left hneg

/-- `cex2Fun` fails `STLC` at `0`, witnessed by `xₙ = -1 / (n + 1)`. -/
theorem not_isSTLCAt_cex2Fun : ¬ IsSTLCAt cex2Fun 0 := by
  rw [isSTLCAt_def]
  rintro (h0 | ⟨y, hy⟩)
  · rw [iInf_cex2Fun, cex2Fun_def] at h0
    norm_num at h0
  · obtain ⟨n, hn⟩ := (hy cex2Seq tendsto_cex2Seq).frequently.exists
    rw [cex2Fun_cex2Seq] at hn
    exact hn.not_ge (cex2Fun_bounded y).1

/-- Global failure of `STLC` for `cex2Fun`. -/
theorem not_isSTLC_cex2Fun : ¬ IsSTLC cex2Fun :=
  fun h ↦ not_isSTLCAt_cex2Fun (by rw [isSTLC_def] at h; exact h 0)

/-- `cex2Fun` fails `ISLSC` at `0`, witnessed by the minimizing sequence `xₙ = -1 / (n + 1)`. -/
theorem not_isISLSCAt_cex2Fun : ¬ IsISLSCAt cex2Fun 0 := by
  rw [isISLSCAt_def]
  rintro (h0 | hno)
  · rw [iInf_cex2Fun, cex2Fun_def] at h0
    norm_num at h0
  · refine hno ⟨cex2Seq, tendsto_cex2Seq, ?_⟩
    rw [isMinimizingSeq_def, iInf_cex2Fun]
    have hcomp : cex2Fun ∘ cex2Seq = fun _ ↦ 0 := funext cex2Fun_cex2Seq
    rw [hcomp]
    exact tendsto_const_nhds

/-- Global failure of `ISLSC` for `cex2Fun`. -/
theorem not_isISLSC_cex2Fun : ¬ IsISLSC cex2Fun :=
  fun h ↦ not_isISLSCAt_cex2Fun (by rw [isISLSC_def] at h; exact h 0)

end Counterexample2

/-! ### 5. Counterexample 3: `LQC ⇏ SWLC` -/

section Counterexample3

/-- Piecewise-linear function on `[-1, 2]` separating `LQC` from `SWLC`. -/
noncomputable def cex3Fun (x : Set.Icc (-1 : ℝ) 2) : EReal :=
  if x.1 ≤ 0 then ((-x.1 : ℝ) : EReal)
  else if x.1 ≤ 1 then ((-x.1 - 1 : ℝ) : EReal)
  else ((x.1 - 3 : ℝ) : EReal)

/-- Definitional unfolding of `cex3Fun`. -/
theorem cex3Fun_def (x : Set.Icc (-1 : ℝ) 2) :
    cex3Fun x =
      if x.1 ≤ 0 then ((-x.1 : ℝ) : EReal)
      else if x.1 ≤ 1 then ((-x.1 - 1 : ℝ) : EReal)
      else ((x.1 - 3 : ℝ) : EReal) := rfl

/-- Boundedness of `cex3Fun` between `-2` and `1`. -/
theorem cex3Fun_bounded (x : Set.Icc (-1 : ℝ) 2) :
    -2 ≤ cex3Fun x ∧ cex3Fun x ≤ 1 := by
  rw [cex3Fun_def]
  have hx1 : -1 ≤ x.1 := x.2.1
  have hx2 : x.1 ≤ 2 := x.2.2
  split_ifs with h0 h1
  · exact ⟨ereal_coe_le_coe_of_le (-2) (-x.1) (ereal_coe_neg_nat 2) rfl (by linarith),
      ereal_coe_le_coe_of_le (-x.1) 1 rfl EReal.coe_one (by linarith)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-2) (-x.1 - 1) (ereal_coe_neg_nat 2) rfl (by linarith),
      ereal_coe_le_coe_of_le (-x.1 - 1) 1 rfl EReal.coe_one (by linarith)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-2) (x.1 - 3) (ereal_coe_neg_nat 2) rfl (by linarith),
      ereal_coe_le_coe_of_le (x.1 - 3) 1 rfl EReal.coe_one (by linarith)⟩

private theorem isLQCAt_cex3Fun_of_ne_zero {x : Set.Icc (-1 : ℝ) 2} (hx : x.1 ≠ 0) :
    IsLQCAt cex3Fun x := by
  rw [isLQCAt_def]
  intro y hy
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : cex3Fun =ᶠ[𝓝 x] fun z ↦ ((-z.1 : ℝ) : EReal) := by
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt] with z hz
      rw [cex3Fun_def, ite_eq_left (le_of_lt hz)]
    have hcont : ContinuousAt cex3Fun x :=
      (continuousAt_coe_ereal continuous_subtype_val.continuousAt.neg).congr hev.symm
    exact hy.le.trans (isLSCAt_of_continuousAt hcont)
  · rcases lt_trichotomy x.1 1 with hx1 | hx1 | hx1
    · have hopen : IsOpen {z : Set.Icc (-1 : ℝ) 2 | 0 < z.1 ∧ z.1 < 1} :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hev : cex3Fun =ᶠ[𝓝 x] fun z ↦ ((-z.1 - 1 : ℝ) : EReal) := by
        filter_upwards [hopen.mem_nhds ⟨hgt, hx1⟩] with z hz
        rw [cex3Fun_def, ite_eq_right (not_le_of_gt hz.1), ite_eq_left (le_of_lt hz.2)]
      have hcont : ContinuousAt cex3Fun x :=
        (continuousAt_coe_ereal
          (continuous_subtype_val.continuousAt.neg.sub continuousAt_const)).congr hev.symm
      exact hy.le.trans (isLSCAt_of_continuousAt hcont)
    · have hxval : cex3Fun x = -2 := by
        rw [cex3Fun_def, ite_eq_right (by linarith), ite_eq_left (by linarith), hx1]
        have hsub : ((-1 - 1 : ℝ) : EReal) = ((-2 : ℝ) : EReal) := by norm_num
        rw [hsub, ereal_coe_neg_nat 2]
      rw [hxval] at hy
      exact False.elim (hy.not_ge (cex3Fun_bounded y).1)
    · have hev : cex3Fun =ᶠ[𝓝 x] fun z ↦ ((z.1 - 3 : ℝ) : EReal) := by
        filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds hx1]
          with z hz
        rw [cex3Fun_def, ite_eq_right (by linarith), ite_eq_right (not_le_of_gt hz)]
      have hcont : ContinuousAt cex3Fun x :=
        (continuousAt_coe_ereal
          (continuous_subtype_val.continuousAt.sub continuousAt_const)).congr hev.symm
      exact hy.le.trans (isLSCAt_of_continuousAt hcont)

/-- `cex3Fun` is lower quasi-continuous (`LQC`). -/
theorem isLQC_cex3Fun : IsLQC cex3Fun := by
  rw [isLQC_def]
  intro x
  by_cases hx : x.1 = 0
  · rw [isLQCAt_def]
    intro y hy
    have hxval : cex3Fun x = 0 := by
      rw [cex3Fun_def, ite_eq_left (le_of_eq hx), hx, neg_zero]
      exact EReal.coe_zero
    rw [hxval] at hy
    have hy_pos : 0 < y.1 := by
      by_contra hny
      have hle0 : y.1 ≤ 0 := not_lt.mp hny
      have hy_nonneg : (0 : EReal) ≤ cex3Fun y := by
        rw [cex3Fun_def, ite_eq_left hle0]
        exact EReal.coe_nonneg.mpr (neg_nonneg.mpr hle0)
      exact hy.not_ge hy_nonneg
    have hy_le : cex3Fun y ≤ -1 := by
      rw [cex3Fun_def, ite_eq_right (not_le_of_gt hy_pos)]
      split_ifs with hy1
      · exact ereal_coe_le_coe_of_le (-y.1 - 1) (-1) rfl ereal_coe_neg_one (by linarith)
      · have hy2 : y.1 ≤ 2 := y.2.2
        exact ereal_coe_le_coe_of_le (y.1 - 3) (-1) rfl ereal_coe_neg_one (by linarith)
    refine hy_le.trans (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    induction c using EReal.rec with
    | bot => exact absurd hc1 not_lt_bot
    | coe r =>
      have hr : r < -1 := by
        rw [← ereal_coe_neg_one, EReal.coe_lt_coe_iff] at hc2
        exact hc2
      have hmin_pos : (0 : ℝ) < min 1 (-1 - r) := lt_min zero_lt_one (by linarith)
      have hopen : IsOpen {z : Set.Icc (-1 : ℝ) 2 | z.1 < min 1 (-1 - r)} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hev : ∀ᶠ z in 𝓝 x, ((r : ℝ) : EReal) ≤ cex3Fun z := by
        filter_upwards [hopen.mem_nhds (show x.1 < min 1 (-1 - r) by rw [hx]; exact hmin_pos)]
          with z hz
        have hz1 : z.1 < 1 := lt_of_lt_of_le hz (min_le_left _ _)
        have hzr : z.1 < -1 - r := lt_of_lt_of_le hz (min_le_right _ _)
        rw [cex3Fun_def]
        split_ifs with hz0 hz1'
        · exact EReal.coe_le_coe_iff.mpr (by linarith)
        · exact EReal.coe_le_coe_iff.mpr (by linarith)
        · exact False.elim (hz1' hz1.le)
      exact hc1.not_ge (le_liminf_of_le (by isBoundedDefault) hev)
    | top => exact absurd hc2 not_top_lt
  · exact isLQCAt_cex3Fun_of_ne_zero hx

private noncomputable def cex3Seq : ℕ → Set.Icc (-1 : ℝ) 2 :=
  fun n ↦ ⟨1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    constructor <;> linarith⟩

private theorem tendsto_cex3Seq :
    Tendsto cex3Seq atTop (𝓝 ⟨0, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  exact tendsto_one_div_add_nat_nhds_zero 2

/-- `cex3Fun` fails `SWLC` at `0`, witnessed by `y = 2` and `xₙ = 1 / (n + 2)`. -/
theorem not_isSWLCAt_cex3Fun : ¬ IsSWLCAt cex3Fun ⟨0, by norm_num⟩ := by
  rw [isSWLCAt_def]
  intro h
  let y : Set.Icc (-1 : ℝ) 2 := ⟨2, by norm_num⟩
  have hy_val : cex3Fun y = -1 := by
    rw [cex3Fun_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    have hsub : ((2 - 3 : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by norm_num
    rw [hsub, ereal_coe_neg_one]
  have hx_val : cex3Fun ⟨0, by norm_num⟩ = 0 := by
    rw [cex3Fun_def, ite_eq_left (by norm_num)]
    norm_num
  have hlt : cex3Fun y < cex3Fun ⟨0, by norm_num⟩ := by
    rw [hy_val, hx_val]
    norm_num
  have hev : ∀ᶠ n in atTop, cex3Fun y ≤ cex3Fun (cex3Seq n) := h y hlt cex3Seq tendsto_cex3Seq
  obtain ⟨n, hn⟩ := hev.frequently.exists
  have hun : cex3Fun (cex3Seq n) = ((-(1 / ((n : ℝ) + 2)) - 1 : ℝ) : EReal) := by
    have hpos : (0 : ℝ) < (cex3Seq n).1 := by dsimp only [cex3Seq]; positivity
    have hle1 : (cex3Seq n).1 ≤ 1 := by
      dsimp only [cex3Seq]
      exact (div_le_one (by positivity)).mpr (by linarith)
    rw [cex3Fun_def, ite_eq_right (not_le_of_gt hpos), ite_eq_left hle1]
    rfl
  rw [hy_val, hun, ← ereal_coe_neg_one, EReal.coe_le_coe_iff] at hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- Global failure of `SWLC` for `cex3Fun`. -/
theorem not_isSWLC_cex3Fun : ¬ IsSWLC cex3Fun :=
  fun h ↦ not_isSWLCAt_cex3Fun (by rw [isSWLC_def] at h; exact h ⟨0, by norm_num⟩)

end Counterexample3

/-! ### 6. Counterexample 4: `LPC ⇏ SLSC` -/

section Counterexample4

/-- Elementary function on `(0, 1]` separating `LPC` from `SLSC`. -/
noncomputable def cex4Fun (x : Set.Ioc (0 : ℝ) 1) : EReal :=
  if x.1 < 1 then (x.1 : EReal) else 2

/-- Definitional unfolding of `cex4Fun`. -/
theorem cex4Fun_def (x : Set.Ioc (0 : ℝ) 1) :
    cex4Fun x = if x.1 < 1 then (x.1 : EReal) else 2 := rfl

/-- Boundedness of `cex4Fun` between `0` and `2`. -/
theorem cex4Fun_bounded (x : Set.Ioc (0 : ℝ) 1) :
    0 ≤ cex4Fun x ∧ cex4Fun x ≤ 2 := by
  rw [cex4Fun_def]
  have hx0 : 0 < x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  split_ifs
  · exact ⟨EReal.coe_nonneg.mpr hx0.le,
      ereal_coe_le_coe_of_le x.1 2 rfl (ereal_coe_nat 2) (by linarith)⟩
  · constructor <;> norm_num

/-- `cex4Fun` is lower pseudo-continuous (`LPC`). -/
theorem isLPC_cex4Fun : IsLPC cex4Fun := by
  rw [isLPC_def]
  intro x
  rw [isLPCAt_iff_eventually_lt]
  intro y hy
  by_cases hx1 : x.1 < 1
  · have hy1 : y.1 < 1 := by
      by_contra hny
      have hy2 : cex4Fun y = 2 := by rw [cex4Fun_def, ite_eq_right hny]
      have hx_eq : cex4Fun x = (x.1 : EReal) := by rw [cex4Fun_def, ite_eq_left hx1]
      rw [hy2, hx_eq] at hy
      have h1 : (x.1 : EReal) < 1 := EReal.coe_lt_coe_iff.mpr hx1
      have h2 : (1 : EReal) < 2 := by norm_num
      exact (h1.trans h2).not_gt hy
    have hyx : y.1 < x.1 := by
      rw [cex4Fun_def, ite_eq_left hy1, cex4Fun_def, ite_eq_left hx1, EReal.coe_lt_coe_iff] at hy
      exact hy
    have hopen : IsOpen {z : Set.Ioc (0 : ℝ) 1 | y.1 < z.1 ∧ z.1 < 1} :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hyx, hx1⟩] with z hz
    rw [cex4Fun_def, ite_eq_left hy1, cex4Fun_def, ite_eq_left hz.2, EReal.coe_lt_coe_iff]
    exact hz.1
  · have hy1 : y.1 < 1 := by
      by_contra hny
      rw [cex4Fun_def, ite_eq_right hny, cex4Fun_def, ite_eq_right hx1] at hy
      exact lt_irrefl _ hy
    have hopen : IsOpen {z : Set.Ioc (0 : ℝ) 1 | y.1 < z.1} :=
      isOpen_lt continuous_const continuous_subtype_val
    filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hy1 (not_lt.mp hx1))] with z hz
    rw [cex4Fun_def, ite_eq_left hy1, cex4Fun_def]
    split_ifs with hz1
    · exact EReal.coe_lt_coe_iff.mpr hz
    · exact (EReal.coe_lt_coe_iff.mpr hy1).trans (by norm_num)

private noncomputable def cex4Seq : ℕ → Set.Ioc (0 : ℝ) 1 :=
  fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    constructor <;> linarith⟩

private theorem tendsto_cex4Seq :
    Tendsto cex4Seq atTop (𝓝 ⟨1, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_one_div_add_nat_nhds_zero 2)

/-- `cex4Fun` fails `SLSC` at `1`, witnessed by `xₙ = 1 - 1 / (n + 2)`. -/
theorem not_isSLSCAt_cex4Fun : ¬ IsSLSCAt cex4Fun ⟨1, by norm_num⟩ := by
  rw [isSLSCAt_def]
  intro h
  have h1 := h cex4Seq tendsto_cex4Seq
  have hlim : Tendsto (cex4Fun ∘ cex4Seq) atTop (𝓝 (1 : EReal)) := by
    have hfun : cex4Fun ∘ cex4Seq = fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : EReal) := by
      ext n
      have hlt : (cex4Seq n).1 < 1 := by
        dsimp only [cex4Seq]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [Function.comp_apply, cex4Fun_def, ite_eq_left hlt]
      rfl
    rw [hfun, ← EReal.coe_one]
    exact tendsto_coe_ereal_of_tendsto (by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_add_nat_nhds_zero 2))
  rw [hlim.liminf_eq] at h1
  have hx_val : cex4Fun ⟨1, by norm_num⟩ = 2 := by
    rw [cex4Fun_def, ite_eq_right (lt_irrefl _)]
  rw [hx_val] at h1
  exact absurd h1 (by norm_num)

/-- Global failure of `SLSC` for `cex4Fun`. -/
theorem not_isSLSC_cex4Fun : ¬ IsSLSC cex4Fun :=
  fun h ↦ not_isSLSCAt_cex4Fun (by rw [isSLSC_def] at h; exact h ⟨1, by norm_num⟩)

/-- Morgan and Scalzo's two-variable function on `[1, 3]^2` separating `LPC` from `LSC`. -/
noncomputable def cex4MorganFun (p : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3) : EReal :=
  if p.1.1 < 2 then ((p.2.1 * (p.1.1 - 2) : ℝ) : EReal)
  else if p.1.1 = 2 then 2
  else ((p.1.1 + 2 : ℝ) : EReal)

/-- Definitional unfolding of `cex4MorganFun`. -/
theorem cex4MorganFun_def (p : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3) :
    cex4MorganFun p =
      if p.1.1 < 2 then ((p.2.1 * (p.1.1 - 2) : ℝ) : EReal)
      else if p.1.1 = 2 then 2
      else ((p.1.1 + 2 : ℝ) : EReal) := rfl

/-- Boundedness of `cex4MorganFun` between `-3` and `5`. -/
theorem cex4MorganFun_bounded (p : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3) :
    -3 ≤ cex4MorganFun p ∧ cex4MorganFun p ≤ 5 := by
  rw [cex4MorganFun_def]
  have hx1 : 1 ≤ p.1.1 := p.1.2.1
  have hx3 : p.1.1 ≤ 3 := p.1.2.2
  have hy1 : 1 ≤ p.2.1 := p.2.2.1
  have hy3 : p.2.1 ≤ 3 := p.2.2.2
  split_ifs with h2 h2eq
  · exact ⟨ereal_coe_le_coe_of_le (-3) (p.2.1 * (p.1.1 - 2)) (ereal_coe_neg_nat 3) rfl
        (by nlinarith),
      ereal_coe_le_coe_of_le (p.2.1 * (p.1.1 - 2)) 5 rfl (ereal_coe_nat 5) (by nlinarith)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-3) 2 (ereal_coe_neg_nat 3) (ereal_coe_nat 2) (by norm_num),
      ereal_coe_le_coe_of_le 2 5 (ereal_coe_nat 2) (ereal_coe_nat 5) (by norm_num)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-3) (p.1.1 + 2) (ereal_coe_neg_nat 3) rfl (by linarith),
      ereal_coe_le_coe_of_le (p.1.1 + 2) 5 rfl (ereal_coe_nat 5) (by linarith)⟩

/-- `cex4MorganFun` is lower pseudo-continuous (`LPC`). -/
theorem isLPC_cex4MorganFun : IsLPC cex4MorganFun := by
  rw [isLPC_def]
  intro p
  rw [isLPCAt_iff_eventually_lt]
  intro q hq
  rcases lt_trichotomy p.1.1 2 with hp2 | hp2 | hp2
  · have hopen : IsOpen {z : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3 | z.1.1 < 2} :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    have hev : cex4MorganFun =ᶠ[𝓝 p] fun z ↦ ((z.2.1 * (z.1.1 - 2) : ℝ) : EReal) := by
      filter_upwards [hopen.mem_nhds hp2] with z hz
      rw [cex4MorganFun_def, ite_eq_left hz]
    have hcont : ContinuousAt cex4MorganFun p := by
      refine (continuousAt_coe_ereal ?_).congr hev.symm
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.mul
        ((continuous_subtype_val.comp continuous_fst).continuousAt.sub continuousAt_const)
    exact continuousAt_const.eventually_lt hcont hq
  · have hq2 : q.1.1 < 2 := by
      by_contra hnq
      have hp_val : cex4MorganFun p = 2 := by
        rw [cex4MorganFun_def, ite_eq_right (by linarith), ite_eq_left hp2]
      rw [hp_val, cex4MorganFun_def, ite_eq_right hnq] at hq
      split_ifs at hq with hqeq
      · exact lt_irrefl _ hq
      · have hqgt : 2 < q.1.1 := lt_of_le_of_ne (not_lt.mp hnq) (Ne.symm hqeq)
        have h4 : (2 : EReal) < ((q.1.1 + 2 : ℝ) : EReal) :=
          ereal_coe_lt_coe_of_lt 2 (q.1.1 + 2) (ereal_coe_nat 2) rfl (by linarith)
        exact h4.not_gt hq
    have hq_val : cex4MorganFun q = ((q.2.1 * (q.1.1 - 2) : ℝ) : EReal) := by
      rw [cex4MorganFun_def, ite_eq_left hq2]
    have hq_neg : q.2.1 * (q.1.1 - 2) < 0 := by
      have hqy : 1 ≤ q.2.1 := q.2.2.1
      nlinarith
    let δ : ℝ := -(q.2.1 * (q.1.1 - 2)) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hopen : IsOpen {z : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3 | 2 - δ < z.1.1} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    filter_upwards [hopen.mem_nhds (show 2 - δ < p.1.1 by rw [hp2]; linarith)] with z hz
    rw [hq_val, cex4MorganFun_def]
    split_ifs with hz2 hzeq
    · rw [EReal.coe_lt_coe_iff]
      have hzy : z.2.1 ≤ 3 := z.2.2.2
      have hz1 : z.1.1 - 2 > -δ := by linarith
      have hmul : -3 * δ ≤ z.2.1 * (z.1.1 - 2) := by nlinarith
      have h4 : q.2.1 * (q.1.1 - 2) = -4 * δ := by dsimp only [δ]; ring
      linarith
    · exact ereal_coe_lt_coe_of_lt (q.2.1 * (q.1.1 - 2)) 2 rfl (ereal_coe_nat 2) (by linarith)
    · have hzgt : 2 < z.1.1 := lt_of_le_of_ne (not_lt.mp hz2) (Ne.symm hzeq)
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · have hopen : IsOpen {z : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3 | 2 < z.1.1} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    have hev : cex4MorganFun =ᶠ[𝓝 p] fun z ↦ ((z.1.1 + 2 : ℝ) : EReal) := by
      filter_upwards [hopen.mem_nhds hp2] with z hz
      rw [cex4MorganFun_def, ite_eq_right (not_lt_of_gt hz), ite_eq_right (ne_of_gt hz)]
    have hcont : ContinuousAt cex4MorganFun p := by
      refine (continuousAt_coe_ereal ?_).congr hev.symm
      exact (continuous_subtype_val.comp continuous_fst).continuousAt.add continuousAt_const
    exact continuousAt_const.eventually_lt hcont hq

/-- `cex4MorganFun` fails `LSC` at `(2, 1)`. -/
theorem not_isLSCAt_cex4MorganFun :
    ¬ IsLSCAt cex4MorganFun (⟨2, by norm_num⟩, ⟨1, by norm_num⟩) := by
  rw [isLSCAt_def, liminf_nhds_eq_iSup_iInf]
  intro hle
  let p₀ : Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3 := (⟨2, by norm_num⟩, ⟨1, by norm_num⟩)
  have hp₀ : cex4MorganFun p₀ = 2 := by
    rw [cex4MorganFun_def, ite_eq_right (by norm_num), ite_eq_left rfl]
  let u : ℕ → Set.Icc (1 : ℝ) 3 × Set.Icc (1 : ℝ) 3 := fun n ↦
    (⟨2 - 1 / ((n : ℝ) + 2), by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      constructor <;> linarith⟩, ⟨1, by norm_num⟩)
  have hu_tendsto : Tendsto u atTop (𝓝 p₀) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ ↦ 2 - 1 / ((n : ℝ) + 2)) atTop (𝓝 2)
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_nat_nhds_zero 2)
  have hsup_le : (⨆ U ∈ 𝓝 p₀, ⨅ z ∈ U, cex4MorganFun z) ≤ 0 := by
    refine iSup₂_le fun U hU ↦ ?_
    have hev : ∀ᶠ n in atTop, u n ∈ U := hu_tendsto hU
    obtain ⟨n, hn⟩ := hev.frequently.exists
    have hun : cex4MorganFun (u n) ≤ 0 := by
      have hlt : (u n).1.1 < 2 := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        change 2 - 1 / ((n : ℝ) + 2) < 2
        linarith
      rw [cex4MorganFun_def, ite_eq_left hlt]
      have hneg : (u n).2.1 * ((u n).1.1 - 2) ≤ 0 := by
        have h1 : (u n).2.1 = 1 := rfl
        rw [h1]
        linarith
      exact EReal.coe_nonpos.mpr hneg
    exact (biInf_le cex4MorganFun hn).trans hun
  have h20 : (2 : EReal) ≤ 0 := hp₀ ▸ hle.trans hsup_le
  exact absurd h20 (by norm_num)

/-- Global failure of `LSC` for `cex4MorganFun`. -/
theorem not_isLSC_cex4MorganFun : ¬ IsLSC cex4MorganFun :=
  fun h ↦ not_isLSCAt_cex4MorganFun
    (by rw [isLSC_def] at h; exact h (⟨2, by norm_num⟩, ⟨1, by norm_num⟩))

end Counterexample4

/-! ### 7. Counterexample 5: `LM ⇏ STWLC` -/

section Counterexample5

/-- Equivalence relation on `ℝ × ℕ` collapsing `{0} × ℕ` to a single point. -/
def cex5Rel (p q : ℝ × ℕ) : Prop :=
  (p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = q.1 ∧ p.2 = q.2)

/-- Definitional unfolding of `cex5Rel`. -/
theorem cex5Rel_def (p q : ℝ × ℕ) :
    cex5Rel p q = ((p.1 = 0 ∧ q.1 = 0) ∨ (p.1 = q.1 ∧ p.2 = q.2)) := rfl

/-- `Setoid` on `ℝ × ℕ` defining `(ℝ × ℕ) / ({0} × ℕ)`. -/
instance cex5Setoid : Setoid (ℝ × ℕ) where
  r := cex5Rel
  iseqv := {
    refl := fun _ ↦ Or.inr ⟨rfl, rfl⟩
    symm := by
      intro p q h
      rw [cex5Rel_def] at h ⊢
      rcases h with ⟨hp, hq⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hq, hp⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩
    trans := by
      intro p q r hpq hqr
      rw [cex5Rel_def] at hpq hqr ⊢
      rcases hpq with ⟨hp, hq⟩ | ⟨hpq1, hpq2⟩ <;>
        rcases hqr with ⟨hq', hr⟩ | ⟨hqr1, hqr2⟩
      · exact Or.inl ⟨hp, hr⟩
      · exact Or.inl ⟨hp, hqr1 ▸ hq⟩
      · exact Or.inl ⟨hpq1.trans hq', hr⟩
      · exact Or.inr ⟨hpq1.trans hqr1, hpq2.trans hqr2⟩
  }

/-- Function on `(ℝ × ℕ) / ({0} × ℕ)` separating `LM` from `STWLC`. -/
noncomputable def cex5Fun : Quotient cex5Setoid → EReal :=
  Quotient.lift
    (fun p : ℝ × ℕ ↦
      if p.1 = 0 then (2 : EReal) else ((Real.exp (-|p.1|) / ((p.2 : ℝ) + 1) : ℝ) : EReal))
    (by
      intro p q h
      change cex5Rel p q at h
      rw [cex5Rel_def] at h
      rcases h with ⟨hp, hq⟩ | ⟨h1, h2⟩
      · simp only [ite_eq_left hp, ite_eq_left hq]
      · rw [Prod.ext h1 h2])

/-- Definitional unfolding of `cex5Fun` on quotient representatives. -/
theorem cex5Fun_def (p : ℝ × ℕ) :
    cex5Fun ⟦p⟧ =
      if p.1 = 0 then 2 else ((Real.exp (-|p.1|) / ((p.2 : ℝ) + 1) : ℝ) : EReal) := rfl

/-- Evaluation of `cex5Fun` on quotient representatives. -/
@[simp]
theorem cex5Fun_mk (x : ℝ) (n : ℕ) :
    cex5Fun ⟦(x, n)⟧ =
      if x = 0 then 2 else ((Real.exp (-|x|) / ((n : ℝ) + 1) : ℝ) : EReal) := rfl

private theorem cex5Fun_mk_le_inv_succ {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    cex5Fun ⟦(x, n)⟧ ≤ ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
  rw [cex5Fun_mk, ite_eq_right hx, EReal.coe_le_coe_iff]
  have hexp : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  exact div_le_div_of_nonneg_right hexp (by positivity)

private theorem cex5Fun_mk_lt_inv_succ {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    cex5Fun ⟦(x, n)⟧ < ((1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
  rw [cex5Fun_mk, ite_eq_right hx, EReal.coe_lt_coe_iff]
  have hexp : Real.exp (-|x|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hx))
  exact div_lt_div_of_pos_right hexp (by positivity)

/-- Boundedness of `cex5Fun` between `0` and `2`. -/
theorem cex5Fun_bounded (q : Quotient cex5Setoid) :
    0 ≤ cex5Fun q ∧ cex5Fun q ≤ 2 := by
  induction q using Quotient.inductionOn with
  | h p =>
    by_cases hx : p.1 = 0
    · rw [← Prod.eta p, cex5Fun_mk, ite_eq_left hx]
      constructor <;> norm_num
    · have h1 : (0 : ℝ) ≤ Real.exp (-|p.1|) / ((p.2 : ℝ) + 1) := by positivity
      have hpos : (0 : EReal) ≤ cex5Fun ⟦p⟧ := by
        rw [← Prod.eta p, cex5Fun_mk, ite_eq_right hx]
        exact EReal.coe_nonneg.mpr h1
      have hinv : ((1 / ((p.2 : ℝ) + 1) : ℝ) : EReal) ≤ 2 :=
        ereal_coe_le_coe_of_le (1 / ((p.2 : ℝ) + 1)) 2 rfl (ereal_coe_nat 2) (by
          have hden : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith
          exact (div_le_one (by positivity)).mpr hden |>.trans (by norm_num))
      exact ⟨hpos, (cex5Fun_mk_le_inv_succ hx p.2).trans hinv⟩

private theorem isOpen_quotient_of_sub_ne_zero {O : Set (ℝ × ℕ)}
    (hO_open : IsOpen O) (hO_sub : ∀ p ∈ O, p.1 ≠ 0) :
    IsOpen (Quotient.mk cex5Setoid '' O) := by
  rw [isOpen_coinduced]
  change IsOpen (Quotient.mk cex5Setoid ⁻¹' (Quotient.mk cex5Setoid '' O))
  have hpre : Quotient.mk cex5Setoid ⁻¹' (Quotient.mk cex5Setoid '' O) = O := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
    rintro ⟨q, hqO, hpq⟩
    have hrel : cex5Rel q p := Quotient.exact hpq
    rw [cex5Rel_def] at hrel
    rcases hrel with ⟨hq0, _⟩ | ⟨h1, h2⟩
    · exact False.elim (hO_sub q hqO hq0)
    · rw [Prod.ext h1.symm h2.symm]
      exact hqO
  rw [hpre]
  exact hO_open

private theorem continuousAt_cex5Fun_of_ne_zero {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    ContinuousAt cex5Fun ⟦(x, n)⟧ := by
  let g : ℝ × ℕ → EReal :=
    fun p ↦ ((Real.exp (-|p.1|) / ((p.2 : ℝ) + 1) : ℝ) : EReal)
  have hg_cont : Continuous g := by
    refine continuous_coe_real_ereal.comp ?_
    refine Continuous.div ?_ ?_ (fun p ↦ by positivity)
    · exact Real.continuous_exp.comp continuous_fst.abs.neg
    · exact (continuous_of_discreteTopology (f := fun m : ℕ ↦ (m : ℝ) + 1)).comp continuous_snd
  intro V hV
  rw [mem_map]
  have hgx : g (x, n) = cex5Fun ⟦(x, n)⟧ := by
    rw [cex5Fun_mk, ite_eq_right hx]
  have hgV : g ⁻¹' V ∈ 𝓝 (x, n) := hg_cont.continuousAt (hgx.symm ▸ hV)
  have hne_open : IsOpen {p : ℝ × ℕ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  obtain ⟨O, hO_sub, hO_open, hxO⟩ := mem_nhds_iff.mp (Filter.inter_mem hgV (hne_open.mem_nhds hx))
  have hU_open : IsOpen (Quotient.mk cex5Setoid '' O) :=
    isOpen_quotient_of_sub_ne_zero hO_open fun p hp ↦ (hO_sub hp).2
  refine mem_nhds_iff.mpr ⟨Quotient.mk cex5Setoid '' O, ?_, hU_open, ⟨(x, n), hxO, rfl⟩⟩
  rintro q ⟨p, hpO, rfl⟩
  have hp_ne : p.1 ≠ 0 := (hO_sub hpO).2
  have hgp : g p = cex5Fun ⟦p⟧ := by
    rw [← Prod.eta p, cex5Fun_mk, ite_eq_right hp_ne]
  have hmem : g p ∈ V := (hO_sub hpO).1
  rw [hgp] at hmem
  exact hmem

private theorem mem_nhds_cex5_zero_of_pos (r : ℕ → ℝ) (hr : ∀ m, 0 < r m) :
    Quotient.mk cex5Setoid '' (⋃ m : ℕ, Set.Ioo (-r m) (r m) ×ˢ {m}) ∈
      𝓝 (⟦(0, 0)⟧ : Quotient cex5Setoid) := by
  let S : Set (ℝ × ℕ) := ⋃ m : ℕ, Set.Ioo (-r m) (r m) ×ˢ {m}
  have hS_mem : ∀ y m, (y, m) ∈ S ↔ |y| < r m := by
    intro y m
    simp only [S, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff, abs_lt]
    exact ⟨fun ⟨k, hk, hkm⟩ ↦ hkm ▸ hk, fun hy ↦ ⟨m, hy, rfl⟩⟩
  have hS_open : IsOpen S :=
    isOpen_iUnion fun m ↦ isOpen_Ioo.prod (isOpen_discrete {m})
  have hU_open : IsOpen (Quotient.mk cex5Setoid '' S) := by
    rw [isOpen_coinduced]
    change IsOpen (Quotient.mk cex5Setoid ⁻¹' (Quotient.mk cex5Setoid '' S))
    have hpre : Quotient.mk cex5Setoid ⁻¹' (Quotient.mk cex5Setoid '' S) = S := by
      ext ⟨y, m⟩
      refine ⟨?_, fun hy ↦ ⟨(y, m), hy, rfl⟩⟩
      rintro ⟨⟨y', m'⟩, hy', hrel⟩
      have hrel' : cex5Rel (y', m') (y, m) := Quotient.exact hrel
      rw [cex5Rel_def] at hrel'
      rcases hrel' with ⟨_, hy0⟩ | ⟨h1, h2⟩
      · have hy0' : y = 0 := hy0
        rw [hS_mem, hy0', abs_zero]
        exact hr m
      · have h1' : y' = y := h1
        have h2' : m' = m := h2
        rw [← h1', ← h2']
        exact hy'
    rw [hpre]
    exact hS_open
  refine hU_open.mem_nhds ⟨(0, 0), ?_, rfl⟩
  rw [hS_mem, abs_zero]
  exact hr 0

private theorem abs_lt_of_mem_cex5_zero_nhds {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) {y : ℝ} {m : ℕ}
    (hy : ⟦(y, m)⟧ ∈ Quotient.mk cex5Setoid '' (⋃ k : ℕ, Set.Ioo (-r k) (r k) ×ˢ {k})) :
    |y| < r m := by
  obtain ⟨⟨y', m'⟩, hy', hym⟩ := hy
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff] at hy'
  obtain ⟨k, ⟨hy1, hy2⟩, hkm⟩ := hy'
  have hrel : cex5Rel (y', m') (y, m) := Quotient.exact hym
  rw [cex5Rel_def] at hrel
  rcases hrel with ⟨_, hy0⟩ | ⟨h1, h2⟩
  · have hy0' : y = 0 := hy0
    rw [hy0', abs_zero]
    exact hr m
  · have h1' : y' = y := h1
    have h2' : m' = m := h2
    have hmk : k = m := hkm.symm.trans h2'
    subst hmk
    rw [← h1', abs_lt]
    exact ⟨hy1, hy2⟩

private theorem isLMAt_cex5Fun_zero : IsLMAt cex5Fun ⟦(0, 0)⟧ := by
  rw [isLMAt_def]
  intro u hu hanti k₀
  by_contra hnot
  have hk₀_lt : cex5Fun (u k₀) < 2 := by
    have h2 : cex5Fun ⟦(0, 0)⟧ = 2 := by rw [cex5Fun_mk, ite_eq_left rfl]
    exact lt_of_not_ge (h2 ▸ hnot)
  let x : ℕ → ℝ := fun k ↦ (Quotient.out (u k)).1
  let n : ℕ → ℕ := fun k ↦ (Quotient.out (u k)).2
  have hu_eq : ∀ k, u k = ⟦(x k, n k)⟧ := fun k ↦ (Quotient.out_eq (u k)).symm
  have hx_ne : ∀ k ≥ k₀, x k ≠ 0 := by
    intro k hk hx0
    have hle : cex5Fun (u k) ≤ cex5Fun (u k₀) := hanti hk
    have hu2 : cex5Fun (u k) = 2 := by
      rw [hu_eq k, cex5Fun_mk, ite_eq_left hx0]
    rw [hu2] at hle
    exact (hle.trans_lt hk₀_lt).false
  by_cases hfreq : ∃ N : ℕ, ∃ᶠ k in atTop, n k = N
  · obtain ⟨N, hN⟩ := hfreq
    obtain ⟨φ, hφ_strict, hφN⟩ := Filter.extraction_of_frequently_atTop hN
    have hφ_tendsto : Tendsto (u ∘ φ) atTop (𝓝 ⟦(0, 0)⟧) :=
      hu.comp hφ_strict.tendsto_atTop
    have hxφ_tendsto : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let r : ℕ → ℝ := fun m ↦ if m = N then ε else 1
      have hr : ∀ m, 0 < r m := fun m ↦ by
        by_cases hm : m = N
        · simp only [r, ite_eq_left hm, hε]
        · simp only [r, ite_eq_right hm, zero_lt_one]
      filter_upwards [hφ_tendsto (mem_nhds_cex5_zero_of_pos r hr)] with j hj
      change (u ∘ φ) j ∈ Quotient.mk cex5Setoid '' (⋃ k : ℕ, Set.Ioo (-r k) (r k) ×ˢ {k}) at hj
      rw [Function.comp_apply, hu_eq (φ j), hφN j] at hj
      have habs := abs_lt_of_mem_cex5_zero_nhds hr hj
      simp only [r, ite_true] at habs
      rwa [Real.dist_eq, sub_zero]
    have hev_k₀ : ∀ᶠ j in atTop, k₀ ≤ φ j := hφ_strict.tendsto_atTop (eventually_ge_atTop k₀)
    obtain ⟨j₀, hj₀⟩ := hev_k₀.frequently.exists
    have hxφ0_ne : x (φ j₀) ≠ 0 := hx_ne (φ j₀) hj₀
    have hlt0 : cex5Fun (u (φ j₀)) < ((1 / ((N : ℝ) + 1) : ℝ) : EReal) := by
      rw [hu_eq (φ j₀), hφN j₀]
      exact cex5Fun_mk_lt_inv_succ hxφ0_ne N
    have hlim_raw : Tendsto (fun j ↦ ((Real.exp (-|x (φ j)|) / ((N : ℝ) + 1) : ℝ) : EReal))
        atTop (𝓝 ((1 / ((N : ℝ) + 1) : ℝ) : EReal)) := by
      have hreal : Tendsto (fun j ↦ Real.exp (-|x (φ j)|) / ((N : ℝ) + 1)) atTop
          (𝓝 (1 / ((N : ℝ) + 1))) := by
        have hexp : Tendsto (fun j ↦ Real.exp (-|x (φ j)|)) atTop (𝓝 1) := by
          have h0 : Real.exp (-|(0 : ℝ)|) = 1 := by simp
          rw [← h0]
          exact (Real.continuous_exp.comp continuous_abs.neg).continuousAt.tendsto.comp
            hxφ_tendsto
        exact hexp.div_const ((N : ℝ) + 1)
      exact tendsto_coe_ereal_of_tendsto hreal
    have hlim : Tendsto (fun j ↦ cex5Fun (u (φ j))) atTop
        (𝓝 ((1 / ((N : ℝ) + 1) : ℝ) : EReal)) := by
      refine hlim_raw.congr' ?_
      filter_upwards [eventually_ge_atTop j₀] with j hj
      have hxj_ne : x (φ j) ≠ 0 := hx_ne (φ j) (hj₀.trans (hφ_strict.monotone hj))
      rw [hu_eq (φ j), hφN j, cex5Fun_mk, ite_eq_right hxj_ne]
    have hle0 : ((1 / ((N : ℝ) + 1) : ℝ) : EReal) ≤ cex5Fun (u (φ j₀)) :=
      le_of_tendsto hlim ((eventually_ge_atTop j₀).mono fun j hj ↦ hanti (hφ_strict.monotone hj))
    exact hlt0.not_ge hle0
  · rw [not_exists] at hfreq
    have hnot_freq : ∀ N : ℕ, ∀ᶠ k in atTop, n k ≠ N := fun N ↦ Filter.not_frequently.mp (hfreq N)
    have hbound_n : ∀ B : ℕ, ∀ᶠ k in atTop, B ≤ n k := by
      intro B
      induction B with
      | zero => exact Eventually.of_forall fun k ↦ Nat.zero_le (n k)
      | succ B ih =>
        exact (ih.and (hnot_freq B)).mono fun k ⟨hk1, hk2⟩ ↦ Nat.lt_of_le_of_ne hk1 hk2.symm
    have step : ∀ M B : ℕ, ∃ k, M ≤ k ∧ B ≤ n k :=
      fun M B ↦ ((eventually_ge_atTop M).and (hbound_n B)).frequently.exists
    let φ : ℕ → ℕ := Nat.rec k₀ (fun _ prev ↦ (step (prev + 1) (n prev + 1)).choose)
    have hφ_ge : ∀ j, k₀ ≤ φ j := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        exact ih.trans
          ((Nat.le_succ (φ j)).trans (step (φ j + 1) (n (φ j) + 1)).choose_spec.1)
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun j ↦
        Nat.lt_of_succ_le (step (φ j + 1) (n (φ j) + 1)).choose_spec.1
    have hn_strict : StrictMono (n ∘ φ) :=
      strictMono_nat_of_lt_succ fun j ↦
        Nat.lt_of_succ_le (step (φ j + 1) (n (φ j) + 1)).choose_spec.2
    classical
    let r : ℕ → ℝ := fun m ↦ if h : ∃ j, n (φ j) = m then |x (φ h.choose)| else 1
    have hr : ∀ m, 0 < r m := by
      intro m
      dsimp only [r]
      by_cases h : ∃ j, n (φ j) = m
      · rw [dite_eq_left h]
        exact abs_pos.mpr (hx_ne (φ h.choose) (hφ_ge h.choose))
      · rw [dite_eq_right h]
        exact zero_lt_one
    have hev_nhds : ∀ᶠ j in atTop,
        (u ∘ φ) j ∈ Quotient.mk cex5Setoid '' (⋃ m : ℕ, Set.Ioo (-r m) (r m) ×ˢ {m}) :=
      (hu.comp hφ_strict.tendsto_atTop) (mem_nhds_cex5_zero_of_pos r hr)
    obtain ⟨j, hj⟩ := hev_nhds.frequently.exists
    rw [Function.comp_apply, hu_eq (φ j)] at hj
    have habs := abs_lt_of_mem_cex5_zero_nhds hr hj
    have hex : ∃ j', n (φ j') = n (φ j) := ⟨j, rfl⟩
    have hj_eq : hex.choose = j :=
      hn_strict.injective (by exact hex.choose_spec : (n ∘ φ) hex.choose = (n ∘ φ) j)
    have hr_eq : r (n (φ j)) = |x (φ j)| := by
      dsimp only [r]
      rw [dite_eq_left hex, hj_eq]
    rw [hr_eq] at habs
    exact lt_irrefl _ habs

/-- `cex5Fun` is lower monotone (`LM`). -/
theorem isLM_cex5Fun : IsLM cex5Fun := by
  rw [isLM_def]
  intro q
  induction q using Quotient.inductionOn with
  | h p =>
    by_cases hx : p.1 = 0
    · have h0 : (⟦p⟧ : Quotient cex5Setoid) = ⟦(0, 0)⟧ :=
        Quotient.sound (Or.inl ⟨hx, rfl⟩)
      rw [h0]
      exact isLMAt_cex5Fun_zero
    · rw [← Prod.eta p]
      exact isLMAt_of_continuousAt (continuousAt_cex5Fun_of_ne_zero hx p.2)

/-- `cex5Fun` fails `STWLC` at `⟦(0, 0)⟧`, witnessed by `xₘ = ⟦(1 / (m + 1), N)⟧` for `1 / (N + 1)
< cex5Fun y`. -/
theorem not_isSTWLCAt_cex5Fun : ¬ IsSTWLCAt cex5Fun ⟦(0, 0)⟧ := by
  rw [isSTWLCAt_def]
  rintro ⟨y, hy⟩
  obtain ⟨⟨x₀, n₀⟩, rfl⟩ := Quotient.exists_rep y
  have hy_pos : ∃ r : ℝ, 0 < r ∧ cex5Fun ⟦(x₀, n₀)⟧ = (r : EReal) := by
    by_cases hx₀ : x₀ = 0
    · refine ⟨2, by norm_num, ?_⟩
      rw [cex5Fun_mk, ite_eq_left hx₀]
      exact (ereal_coe_nat 2).symm
    · refine ⟨Real.exp (-|x₀|) / ((n₀ : ℝ) + 1), by positivity, ?_⟩
      rw [cex5Fun_mk, ite_eq_right hx₀]
  obtain ⟨r, hr_pos, hy_eq⟩ := hy_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
  let u : ℕ → Quotient cex5Setoid := fun m ↦ ⟦(1 / ((m : ℝ) + 1), N)⟧
  have hu_tendsto : Tendsto u atTop (𝓝 ⟦(0, 0)⟧) := by
    have h0 : (⟦(0, N)⟧ : Quotient cex5Setoid) = ⟦(0, 0)⟧ :=
      Quotient.sound (Or.inl ⟨rfl, rfl⟩)
    rw [← h0]
    refine continuous_quotient_mk'.continuousAt.tendsto.comp ?_
    exact Tendsto.prodMk_nhds (tendsto_one_div_add_nat_nhds_zero 1) tendsto_const_nhds
  have hle := hy u hu_tendsto
  have hlim_le : liminf (cex5Fun ∘ u) atTop ≤ ((1 / ((N : ℝ) + 1) : ℝ) : EReal) := by
    refine liminf_le_of_frequently_le (Eventually.of_forall fun m ↦ ?_).frequently
      (by isBoundedDefault)
    have hm_ne : (1 / ((m : ℝ) + 1) : ℝ) ≠ 0 := by positivity
    exact cex5Fun_mk_le_inv_succ hm_ne N
  have hlt : ((1 / ((N : ℝ) + 1) : ℝ) : EReal) < cex5Fun ⟦(x₀, n₀)⟧ := by
    rw [hy_eq, EReal.coe_lt_coe_iff]
    exact hN
  exact (hle.trans hlim_le).not_gt hlt

/-- Global failure of `STWLC` for `cex5Fun`. -/
theorem not_isSTWLC_cex5Fun : ¬ IsSTWLC cex5Fun :=
  fun h ↦ not_isSTWLCAt_cex5Fun (by rw [isSTWLC_def] at h; exact h ⟦(0, 0)⟧)

end Counterexample5

/-! ### 8. Counterexample 6: `UBLSCA ⇏ SDSC` -/

section Counterexample6

/-- Piecewise-linear function on `[-1, 1]` separating `UBLSCA` from `SDSC`. -/
noncomputable def cex6Fun (x : Set.Icc (-1 : ℝ) 1) : EReal :=
  if x.1 ≤ 0 then -1
  else if x.1 < 1 then ((1 - x.1 : ℝ) : EReal)
  else 1

/-- Definitional unfolding of `cex6Fun`. -/
theorem cex6Fun_def (x : Set.Icc (-1 : ℝ) 1) :
    cex6Fun x =
      if x.1 ≤ 0 then -1
      else if x.1 < 1 then ((1 - x.1 : ℝ) : EReal)
      else 1 := rfl

/-- Boundedness of `cex6Fun` between `-1` and `1`. -/
theorem cex6Fun_bounded (x : Set.Icc (-1 : ℝ) 1) :
    -1 ≤ cex6Fun x ∧ cex6Fun x ≤ 1 := by
  rw [cex6Fun_def]
  have hx1 : x.1 ≤ 1 := x.2.2
  split_ifs with h0 h1
  · exact ⟨le_rfl, ereal_coe_le_coe_of_le (-1) 1 ereal_coe_neg_one EReal.coe_one (by norm_num)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-1) (1 - x.1) ereal_coe_neg_one rfl (by linarith),
      ereal_coe_le_coe_of_le (1 - x.1) 1 rfl EReal.coe_one (by linarith)⟩
  · exact ⟨ereal_coe_le_coe_of_le (-1) 1 ereal_coe_neg_one EReal.coe_one (by norm_num), le_rfl⟩

/-- Global infimum of `cex6Fun` is `-1`. -/
theorem iInf_cex6Fun : (⨅ x : Set.Icc (-1 : ℝ) 1, cex6Fun x) = -1 := by
  refine le_antisymm ?_ (le_iInf fun x ↦ (cex6Fun_bounded x).1)
  calc
    (⨅ x : Set.Icc (-1 : ℝ) 1, cex6Fun x) ≤ cex6Fun ⟨0, by norm_num⟩ :=
      iInf_le cex6Fun ⟨0, by norm_num⟩
    _ = -1 := by rw [cex6Fun_def, ite_eq_left (by norm_num)]

/-- `cex6Fun` is uniformly below lower semi-continuous from above (`UBLSCA`), witnessed by
`a = -1 / 2`. -/
theorem isUBLSCA_cex6Fun : IsUBLSCA cex6Fun := by
  rw [isUBLSCA_def]
  refine ⟨((-1 / 2 : ℝ) : EReal), ?_, ?_⟩
  · rw [iInf_cex6Fun]
    exact ereal_coe_lt_coe_of_lt (-1) (-1 / 2) ereal_coe_neg_one rfl (by norm_num)
  · intro x I _ _ hne u hu _ hbound L hL
    have hu_nonpos : ∀ α : I, (u α).1 ≤ 0 := by
      intro α
      by_contra hpos
      have hgt0 : 0 < (u α).1 := lt_of_not_ge hpos
      have hge0 : (0 : EReal) ≤ cex6Fun (u α) := by
        rw [cex6Fun_def, ite_eq_right hpos]
        split_ifs with hlt1
        · exact EReal.coe_nonneg.mpr (by linarith)
        · exact zero_le_one
      have hlt : ((-1 / 2 : ℝ) : EReal) < 0 := EReal.coe_lt_coe_iff.mpr (by norm_num)
      exact ((hbound α).trans_lt hlt).not_ge hge0
    have hx_nonpos : x.1 ≤ 0 :=
      isClosed_Iic.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp hu)
        (Eventually.of_forall hu_nonpos)
    have hx_eq : cex6Fun x = -1 := by rw [cex6Fun_def, ite_eq_left hx_nonpos]
    have hcomp : cex6Fun ∘ u = fun _ : I ↦ -1 := by
      ext α
      rw [Function.comp_apply, cex6Fun_def, ite_eq_left (hu_nonpos α)]
    rw [hcomp] at hL
    have hL_eq : L = -1 := tendsto_nhds_unique hL tendsto_const_nhds
    rw [hx_eq, hL_eq]

private noncomputable def cex6Seq : ℕ → Set.Icc (-1 : ℝ) 1 :=
  fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    constructor <;> linarith⟩

private theorem tendsto_cex6Seq :
    Tendsto cex6Seq atTop (𝓝 ⟨1, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_one_div_add_nat_nhds_zero 2)

private theorem cex6Fun_cex6Seq (n : ℕ) :
    cex6Fun (cex6Seq n) = ((1 / ((n : ℝ) + 2) : ℝ) : EReal) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hgt0 : ¬ ((cex6Seq n).1 ≤ 0) := by
    change ¬ (1 - 1 / ((n : ℝ) + 2) ≤ 0)
    linarith
  have hlt1 : (cex6Seq n).1 < 1 := by
    change 1 - 1 / ((n : ℝ) + 2) < 1
    linarith
  rw [cex6Fun_def, ite_eq_right hgt0, ite_eq_left hlt1]
  congr 1
  change 1 - (1 - 1 / ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2)
  ring

/-- `cex6Fun` fails `SDSC` at `1`, witnessed by `xₙ = 1 - 1 / (n + 2)`. -/
theorem not_isSDSCAt_cex6Fun : ¬ IsSDSCAt cex6Fun ⟨1, by norm_num⟩ := by
  rw [isSDSCAt_def]
  intro h
  have hstrict : StrictAnti (cex6Fun ∘ cex6Seq) := by
    intro m n hmn
    rw [Function.comp_apply, Function.comp_apply, cex6Fun_cex6Seq, cex6Fun_cex6Seq,
      EReal.coe_lt_coe_iff]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 2)
  have hlim : Tendsto (cex6Fun ∘ cex6Seq) atTop (𝓝 (0 : EReal)) := by
    have hfun : cex6Fun ∘ cex6Seq = fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : EReal) :=
      funext cex6Fun_cex6Seq
    rw [hfun, ← EReal.coe_zero]
    exact tendsto_coe_ereal_of_tendsto (tendsto_one_div_add_nat_nhds_zero 2)
  have hle := h cex6Seq tendsto_cex6Seq hstrict 0 hlim
  have hx1 : cex6Fun ⟨1, by norm_num⟩ = 1 := by
    rw [cex6Fun_def, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
  rw [hx1] at hle
  exact absurd hle (by norm_num)

/-- Global failure of `SDSC` for `cex6Fun`. -/
theorem not_isSDSC_cex6Fun : ¬ IsSDSC cex6Fun :=
  fun h ↦ not_isSDSCAt_cex6Fun (by rw [isSDSC_def] at h; exact h ⟨1, by norm_num⟩)

end Counterexample6

end Papers.arxiv_2504_07451
