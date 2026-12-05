module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24117.AlphaJSLimits

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Counterexample to the Markov-Chain Lautum Information Difference Formula

Explicit binary symmetric Markov chain $Y \to X \to Z$ on `Bool × Bool × Bool` refuting the
reverse-KL chain-rule identity
$D_{\mathrm{KL}}(P_{Y\mid Z} P_{X\mid Z} \Vert P_{Y,X\mid Z} \mid P_Z) = L(X; Y) - L(Z; Y)$
for Lautum information in *"Bounds on the Excess Minimum Risk via Generalized Information Divergence
Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and Tamás Linder. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.exists_markov_lautum_chain_rule_counterexample` — non-degenerate
  binary Markov chain $Y \to X \to Z$ with finite positive Lautum information where the
  conditional reverse-KL divergence differs from $L(X; Y) - L(Z; Y)$.

## Source correspondence

Addresses the displayed Lautum-information equality in `paper.tex`
(`paper.tex:594`).

## Formalization Notes

In `\label{RemAJS1}` (`paper.tex:590–596`), the identity
$D_{\mathrm{KL}}(P_{Y\mid Z} P_{X\mid Z} \Vert P_{Y,X\mid Z} \mid P_Z) = L(X; Y) - L(Z; Y)$
for Lautum information $L(U; V) = D_{\mathrm{KL}}(P_U P_V \Vert P_{U,V})$ does not hold in
general for Markov chains $Y \to X \to Z$, because integrating fiberwise reverse KL against $P_Z$
weights the $(Y, Z)$-marginal by $P_{Y,Z}$ rather than $P_Y P_Z$.
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

private def toRealBit (b : Bool) : ℝ := if b then 1 else 0
private noncomputable def fromRealBit (r : ℝ) : Bool := by classical exact decide (r = 1)
private lemma fromRealBit_toRealBit (b : Bool) : fromRealBit (toRealBit b) = b := by
  classical cases b <;> simp [toRealBit, fromRealBit]
private lemma measurable_toRealBit : Measurable toRealBit := measurable_of_countable _
private lemma measurable_fromRealBit : Measurable fromRealBit := by
  classical refine measurable_to_countable' fun b ↦ ?_
  cases b
  · rw [show fromRealBit ⁻¹' {false} = ({1} : Set ℝ)ᶜ by ext r; simp [fromRealBit]]
    exact (measurableSet_singleton _).compl
  · rw [show fromRealBit ⁻¹' {true} = ({1} : Set ℝ) by ext r; simp [fromRealBit]]
    exact measurableSet_singleton _

private lemma klDiv_map_toRealBit_prod {P Q : Measure (Bool × Bool)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    klDiv (P.map (Prod.map toRealBit toRealBit)) (Q.map (Prod.map toRealBit toRealBit)) =
      klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q (measurable_toRealBit.prodMap measurable_toRealBit)) ?_
  have h := klDiv_map_le (P.map (Prod.map toRealBit toRealBit))
    (Q.map (Prod.map toRealBit toRealBit)) (measurable_fromRealBit.prodMap measurable_fromRealBit)
  have hinv : Prod.map fromRealBit fromRealBit ∘ Prod.map toRealBit toRealBit = id := by
    ext ⟨a, b⟩ <;> simp [fromRealBit_toRealBit]
  rwa [Measure.map_map (measurable_fromRealBit.prodMap measurable_fromRealBit)
      (measurable_toRealBit.prodMap measurable_toRealBit),
    Measure.map_map (measurable_fromRealBit.prodMap measurable_fromRealBit)
      (measurable_toRealBit.prodMap measurable_toRealBit), hinv, Measure.map_id,
    Measure.map_id] at h

private lemma condDistrib_map_toRealBit {Ω α₀ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₀] [StandardBorelSpace α₀] [Nonempty α₀]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → α₀} {B : Ω → Bool} (hA : Measurable A) (hB : Measurable B)
    {φ : α₀ → α} {ψ : Bool → β} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hψ_inj : Function.Injective ψ) (b : Bool) (hB_ne : (μ.map B) {b} ≠ 0) :
    condDistrib (φ ∘ A) (ψ ∘ B) μ (ψ b) = (condDistrib A B μ b).map φ := by
  have hB' : Measurable (ψ ∘ B) := hψ.comp hB; have hA' : Measurable (φ ∘ A) := hφ.comp hA
  have h_eq : (μ.map (ψ ∘ B)) {ψ b} = (μ.map B) {b} := by
    rw [Measure.map_apply hB' (measurableSet_singleton _),
      show (ψ ∘ B) ⁻¹' {ψ b} = B ⁻¹' {b} by ext ω; simp [hψ_inj.eq_iff],
      Measure.map_apply hB (measurableSet_singleton _)]
  refine Measure.ext fun s hs ↦ ?_
  rw [condDistrib_apply_of_ne_zero hB' hA' (ψ b) (h_eq ▸ hB_ne) s, Measure.map_apply hφ hs,
    condDistrib_apply_of_ne_zero hB hA b hB_ne (φ ⁻¹' s), h_eq]
  congr 2
  rw [Measure.map_apply (hB'.prodMk hA') ((measurableSet_singleton _).prod hs),
    Measure.map_apply (hB.prodMk hA) ((measurableSet_singleton _).prod (hφ hs))]
  congr 1; ext ω; simp [hψ_inj.eq_iff]

private lemma toRealBit_inj : Function.Injective toRealBit := by
  intro a b h; cases a <;> cases b <;> simp_all [toRealBit]

private lemma klDiv_bool_prod_eq_of_singleton
    {P Q : Measure (Bool × Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p00 p01 p10 p11 q00 q01 q10 q11 : ℝ}
    (hp00 : 0 ≤ p00) (hp01 : 0 ≤ p01) (hp10 : 0 ≤ p10) (hp11 : 0 ≤ p11)
    (hq00 : 0 < q00) (hq01 : 0 < q01) (hq10 : 0 < q10) (hq11 : 0 < q11)
    (hP : ∀ a b : Bool,
      P {(a, b)} = ENNReal.ofReal (cond a (cond b p11 p10) (cond b p01 p00)))
    (hQ : ∀ a b : Bool,
      Q {(a, b)} = ENNReal.ofReal (cond a (cond b q11 q10) (cond b q01 q00))) :
    klDiv P Q = ENNReal.ofReal
      (p11 * Real.log (p11 / q11) + p10 * Real.log (p10 / q10) +
        (p01 * Real.log (p01 / q01) + p00 * Real.log (p00 / q00))) := by
  have hQ_ne : ∀ x : Bool × Bool, Q {x} ≠ 0 := fun ⟨a, b⟩ ↦ by
    rw [hQ, ENNReal.ofReal_ne_zero_iff]; cases a <;> cases b <;> assumption
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne,
    show P.real Set.univ = 1 from by simp [measureReal_def],
    show Q.real Set.univ = 1 from by simp [measureReal_def], Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, measureReal_def, hP, hQ, Bool.cond_true, Bool.cond_false,
    ENNReal.toReal_ofReal hp00, ENNReal.toReal_ofReal hp01,
    ENNReal.toReal_ofReal hp10, ENNReal.toReal_ofReal hp11,
    ENNReal.toReal_ofReal hq00.le, ENNReal.toReal_ofReal hq01.le,
    ENNReal.toReal_ofReal hq10.le, ENNReal.toReal_ofReal hq11.le]
  congr 1; ring

private lemma lautumInfo_toRealBit_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U0 V0 : Ω → Bool} (hU0 : Measurable U0) (hV0 : Measurable V0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hU_law : ∀ u : Bool, (μ.map U0) {u} = ENNReal.ofReal (1 / 2))
    (hV_law : ∀ v : Bool, (μ.map V0) {v} = ENNReal.ofReal (1 / 2))
    (hUV_law : ∀ u v : Bool, (μ.map fun ω ↦ (U0 ω, V0 ω)) {(u, v)} =
      ENNReal.ofReal (if u = v then a else b)) :
    lautumInfo (toRealBit ∘ U0) (toRealBit ∘ V0) μ =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.log (1 / 4 / a) + Real.log (1 / 4 / b))) := by
  have : IsProbabilityMeasure (μ.map U0) :=
    (Measure.isProbabilityMeasure_map_iff hU0.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map V0) :=
    (Measure.isProbabilityMeasure_map_iff hV0.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map fun ω ↦ (U0 ω, V0 ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hU0.prodMk hV0).aemeasurable).mpr inferInstance
  have hmap : (μ.map fun ω ↦ ((toRealBit ∘ U0) ω, (toRealBit ∘ V0) ω)) =
      (μ.map fun ω ↦ (U0 ω, V0 ω)).map (Prod.map toRealBit toRealBit) := by
    rw [Measure.map_map (measurable_toRealBit.prodMap measurable_toRealBit) (hU0.prodMk hV0)]; rfl
  have hprod : (μ.map (toRealBit ∘ U0)).prod (μ.map (toRealBit ∘ V0)) =
      ((μ.map U0).prod (μ.map V0)).map (Prod.map toRealBit toRealBit) := by
    rw [← Measure.map_prod_map _ _ measurable_toRealBit measurable_toRealBit,
      Measure.map_map measurable_toRealBit hU0, Measure.map_map measurable_toRealBit hV0]
  rw [lautumInfo_def, hmap, hprod, klDiv_map_toRealBit_prod,
    klDiv_bool_prod_eq_of_singleton (p00 := 1 / 4) (p01 := 1 / 4) (p10 := 1 / 4) (p11 := 1 / 4)
      (q00 := a) (q01 := b) (q10 := b) (q11 := a)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb hb ha
      (fun u v ↦ by
        rw [← Set.singleton_prod_singleton, Measure.prod_prod, hU_law, hV_law,
          ← ENNReal.ofReal_mul (by norm_num)]
        cases u <;> cases v <;> norm_num)
      (fun u v ↦ by rw [hUV_law]; cases u <;> cases v <;> simp)]
  congr 1; ring

/-- Explicit binary Markov chain $Y \to X \to Z$ on `Bool × Bool × Bool` refuting
$D_{\mathrm{KL}}(P_{Y \mid Z} P_{X \mid Z} \Vert P_{Y,X \mid Z} \mid P_Z) = L(X; Y) - L(Z; Y)$
for Lautum information even when $Y \to X \to Z$ is a non-degenerate Markov chain with finite
positive Lautum information. -/
theorem exists_markov_lautum_chain_rule_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Y X Z : Ω → ℝ),
      Measurable Y ∧ Measurable X ∧ Measurable Z ∧
        (∃ hX : Measurable X, Y ⟂ᵢ[X, hX; μ] Z) ∧
        lautumInfo X Y μ ≠ ⊤ ∧ lautumInfo Z Y μ ≠ ⊤ ∧
        0 < lautumInfo X Y μ ∧ 0 < lautumInfo Z Y μ ∧
        (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)).toReal ≠
          (lautumInfo X Y μ).toReal - (lautumInfo Z Y μ).toReal := by
  let b1 : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
  let b2 : Measure Bool :=
    ENNReal.ofReal (2 / 3) • Measure.dirac false + ENNReal.ofReal (1 / 3) • Measure.dirac true
  have : IsProbabilityMeasure b1 := ⟨by
    simp only [b1, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have : IsProbabilityMeasure b2 := ⟨by
    simp only [b2, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let μ : Measure (Bool × Bool × Bool) := b1.prod (b2.prod b2)
  let Y0 : Bool × Bool × Bool → Bool := fun ω ↦ ω.1
  let X0 : Bool × Bool × Bool → Bool := fun ω ↦ xor ω.1 ω.2.1
  let Z0 : Bool × Bool × Bool → Bool := fun ω ↦ xor (xor ω.1 ω.2.1) ω.2.2
  let Y := toRealBit ∘ Y0; let X := toRealBit ∘ X0; let Z := toRealBit ∘ Z0
  have hY0 : Measurable Y0 := measurable_of_countable _
  have hX0 : Measurable X0 := measurable_of_countable _
  have hZ0 : Measurable Z0 := measurable_of_countable _
  have hY := measurable_toRealBit.comp hY0; have hX := measurable_toRealBit.comp hX0
  have hZ := measurable_toRealBit.comp hZ0
  have hb1 : ∀ b : Bool, b1 {b} = ENNReal.ofReal (1 / 2) := fun b ↦ by cases b <;> simp [b1]
  have hb2 : ∀ b : Bool, b2 {b} = ENNReal.ofReal (if b then 1 / 3 else 2 / 3) := fun b ↦ by
    cases b <;> simp [b2]
  have hμ_sing : ∀ a b c : Bool, μ {(a, b, c)} =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((if b then 1 / 3 else 2 / 3) *
        (if c then 1 / 3 else 2 / 3))) := fun a b c ↦ by
    rw [show ({(a, b, c)} : Set (Bool × Bool × Bool)) = {a} ×ˢ ({b} ×ˢ {c}) by
        ext ⟨x, y, z⟩; simp,
      Measure.prod_prod, Measure.prod_prod, hb1, hb2, hb2,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
  have h_law_XY0 : ∀ x y : Bool, (μ.map fun ω ↦ (X0 ω, Y0 ω)) {(x, y)} =
      ENNReal.ofReal (if x = y then 1 / 3 else 1 / 6) := fun x y ↦ by
    rw [Measure.map_apply (hX0.prodMk hY0) (measurableSet_singleton _),
      show (fun ω ↦ (X0 ω, Y0 ω)) ⁻¹' {(x, y)} = {(y, xor y x, false)} ∪ {(y, xor y x, true)} by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> simp [X0, Y0],
      measure_union (by simp) (measurableSet_singleton _), hμ_sing, hμ_sing,
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases x <;> cases y <;> norm_num
  have h_law_ZY0 : ∀ z y : Bool, (μ.map fun ω ↦ (Z0 ω, Y0 ω)) {(z, y)} =
      ENNReal.ofReal (if z = y then 5 / 18 else 2 / 9) := fun z y ↦ by
    rw [Measure.map_apply (hZ0.prodMk hY0) (measurableSet_singleton _),
      show (fun ω ↦ (Z0 ω, Y0 ω)) ⁻¹' {(z, y)} =
        {(y, false, xor y z)} ∪ {(y, true, xor (not y) z)} by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases z <;> cases y <;> simp [Z0, Y0],
      measure_union (by simp) (measurableSet_singleton _), hμ_sing, hμ_sing,
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases z <;> cases y <;> norm_num
  have h_law_ZX0 : ∀ z x : Bool, (μ.map fun ω ↦ (Z0 ω, X0 ω)) {(z, x)} =
      ENNReal.ofReal (if z = x then 1 / 3 else 1 / 6) := fun z x ↦ by
    rw [Measure.map_apply (hZ0.prodMk hX0) (measurableSet_singleton _),
      show (fun ω ↦ (Z0 ω, X0 ω)) ⁻¹' {(z, x)} =
        {(x, false, xor x z)} ∪ {(not x, true, xor x z)} by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases z <;> cases x <;> simp [Z0, X0],
      measure_union (by simp) (measurableSet_singleton _), hμ_sing, hμ_sing,
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases z <;> cases x <;> norm_num
  have h_law_X0 : ∀ x : Bool, (μ.map X0) {x} = ENNReal.ofReal (1 / 2) := fun x ↦ by
    rw [← Measure.fst_map_prodMk hX0 hY0, Measure.fst_apply (measurableSet_singleton _),
      show Prod.fst ⁻¹' ({x} : Set Bool) = {(x, false)} ∪ {(x, true)} by
        ext ⟨a, b⟩; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton _), h_law_XY0, h_law_XY0,
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases x <;> norm_num
  have h_law_Y0 : ∀ y : Bool, (μ.map Y0) {y} = ENNReal.ofReal (1 / 2) := fun y ↦ by
    rw [Measure.map_apply hY0 (measurableSet_singleton _),
      show Y0 ⁻¹' {y} = {y} ×ˢ Set.univ by ext ⟨a, b, c⟩; simp [Y0],
      Measure.prod_prod, measure_univ, mul_one, hb1]
  have h_law_Z0 : ∀ z : Bool, (μ.map Z0) {z} = ENNReal.ofReal (1 / 2) := fun z ↦ by
    rw [← Measure.fst_map_prodMk hZ0 hY0, Measure.fst_apply (measurableSet_singleton _),
      show Prod.fst ⁻¹' ({z} : Set Bool) = {(z, false)} ∪ {(z, true)} by
        ext ⟨a, b⟩; cases b <;> simp,
      measure_union (by simp) (measurableSet_singleton _), h_law_ZY0, h_law_ZY0,
      ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases z <;> norm_num
  have h_law_ZYX0 : ∀ z y x : Bool, (μ.map fun ω ↦ (Z0 ω, Y0 ω, X0 ω)) {(z, y, x)} =
      ENNReal.ofReal ((1 / 2 : ℝ) * ((if xor y x then 1 / 3 else 2 / 3) *
        (if xor x z then 1 / 3 else 2 / 3))) := fun z y x ↦ by
    rw [Measure.map_apply (hZ0.prodMk (hY0.prodMk hX0)) (measurableSet_singleton _),
      show (fun ω ↦ (Z0 ω, Y0 ω, X0 ω)) ⁻¹' {(z, y, x)} = {(y, xor y x, xor x z)} by
        ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases z <;> cases y <;> cases x <;>
          simp [Z0, Y0, X0],
      hμ_sing]
  have hX0_ne : ∀ x : Bool, (μ.map X0) {x} ≠ 0 := fun x ↦ by
    rw [h_law_X0, ENNReal.ofReal_ne_zero_iff]; norm_num
  have hZ0_ne : ∀ z : Bool, (μ.map Z0) {z} ≠ 0 := fun z ↦ by
    rw [h_law_Z0, ENNReal.ofReal_ne_zero_iff]; norm_num
  have hmarkov0 : Y0 ⟂ᵢ[X0, hX0; μ] Z0 := by
    rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY0 hZ0 hX0]
    refine Measure.ext_of_singleton fun ⟨x, y, z⟩ ↦ ?_
    have h_bind : ((Kernel.id ×ₖ (condDistrib Y0 X0 μ ×ₖ condDistrib Z0 X0 μ)) ∘ₘ μ.map X0)
        {(x, y, z)} =
        (μ.map X0) {x} * (condDistrib Y0 X0 μ x {y} * condDistrib Z0 X0 μ x {z}) := by
      rw [Measure.bind_apply (measurableSet_singleton _) (by fun_prop), lintegral_fintype,
        Finset.sum_eq_single x]
      · rw [show ({(x, y, z)} : Set (Bool × Bool × Bool)) = {x} ×ˢ ({y} ×ˢ {z}) by
            ext ⟨a, b, c⟩; simp, Kernel.prod_apply_prod, Kernel.id_apply,
          Measure.dirac_apply_of_mem (Set.mem_singleton x), one_mul, Kernel.prod_apply_prod,
          mul_comm]
      · intro x' _ hx'
        rw [show ({(x, y, z)} : Set (Bool × Bool × Bool)) = {x} ×ˢ {(y, z)} from
            Set.singleton_prod_singleton.symm, Kernel.prod_apply_prod, Kernel.id_apply,
          Measure.dirac_apply' x' (measurableSet_singleton _),
          Set.indicator_of_notMem (by simpa [eq_comm] using hx'), zero_mul, zero_mul]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have h_XYZ0 : (μ.map fun ω ↦ (X0 ω, Y0 ω, Z0 ω)) {(x, y, z)} =
        ENNReal.ofReal ((1 / 2 : ℝ) * ((if xor y x then 1 / 3 else 2 / 3) *
          (if xor x z then 1 / 3 else 2 / 3))) := by
      rw [Measure.map_apply (hX0.prodMk (hY0.prodMk hZ0)) (measurableSet_singleton _),
        show (fun ω ↦ (X0 ω, Y0 ω, Z0 ω)) ⁻¹' {(x, y, z)} = {(y, xor y x, xor x z)} by
          ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
            simp [X0, Y0, Z0],
        hμ_sing]
    have h_XZ0 : (μ.map fun ω ↦ (X0 ω, Z0 ω)) {(x, z)} =
        ENNReal.ofReal (if x = z then 1 / 3 else 1 / 6) := by
      have hswap : (μ.map fun ω ↦ (X0 ω, Z0 ω)) = (μ.map fun ω ↦ (Z0 ω, X0 ω)).map Prod.swap := by
        rw [Measure.map_map measurable_swap (hZ0.prodMk hX0)]; rfl
      rw [hswap, Measure.map_apply measurable_swap (measurableSet_singleton _),
        show Prod.swap ⁻¹' ({(x, z)} : Set (Bool × Bool)) = {(z, x)} by
          ext ⟨a, b⟩; simp [and_comm], h_law_ZX0]
      simp only [eq_comm]
    rw [h_bind, condDistrib_apply_of_ne_zero hX0 hY0 x (hX0_ne x) {y},
      condDistrib_apply_of_ne_zero hX0 hZ0 x (hX0_ne x) {z}, Set.singleton_prod_singleton,
      Set.singleton_prod_singleton, h_XYZ0, h_law_X0, h_law_XY0, h_XZ0,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    cases x <;> cases y <;> cases z <;> norm_num
  have hmarkov : Y ⟂ᵢ[X, hX; μ] Z := by
    have hcomap : (inferInstance : MeasurableSpace ℝ).comap (toRealBit ∘ X0) =
        (inferInstance : MeasurableSpace Bool).comap X0 := by
      have h_eq : fromRealBit ∘ (toRealBit ∘ X0) = X0 :=
        funext fun ω ↦ fromRealBit_toRealBit (X0 ω)
      refine le_antisymm (fun s ⟨t, ht, hst⟩ ↦ ⟨toRealBit ⁻¹' t, measurable_toRealBit ht, hst⟩)
        fun s ⟨t, ht, hst⟩ ↦ ⟨fromRealBit ⁻¹' t, measurable_fromRealBit ht, by
          rw [← hst]; change (fromRealBit ∘ (toRealBit ∘ X0)) ⁻¹' t = X0 ⁻¹' t; rw [h_eq]⟩
    have h_comp : Y ⟂ᵢ[X0, hX0; μ] Z := hmarkov0.comp measurable_toRealBit measurable_toRealBit
    rw [condIndepFun_iff _ hX.comap_le Y Z hY hZ]
    rw [condIndepFun_iff _ hX0.comap_le Y Z hY hZ] at h_comp
    intro t1 t2 ht1 ht2
    have h12 := h_comp t1 t2 ht1 ht2
    change (μ[(t1 ∩ t2).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (toRealBit ∘ X0) _]) =ᵐ[μ] _
    rw [hcomap]
    exact h12
  have hL_XY : lautumInfo X Y μ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (9 / 8)) := by
    rw [lautumInfo_toRealBit_eq hX0 hY0 (1 / 3) (1 / 6) (by norm_num) (by norm_num)
      h_law_X0 h_law_Y0 h_law_XY0, show (1 / 4 : ℝ) / (1 / 3) = 3 / 4 by norm_num,
      show (1 / 4 : ℝ) / (1 / 6) = 3 / 2 by norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hL_ZY : lautumInfo Z Y μ = ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (81 / 80)) := by
    rw [lautumInfo_toRealBit_eq hZ0 hY0 (5 / 18) (2 / 9) (by norm_num) (by norm_num)
      h_law_Z0 h_law_Y0 h_law_ZY0, show (1 / 4 : ℝ) / (5 / 18) = 9 / 10 by norm_num,
      show (1 / 4 : ℝ) / (2 / 9) = 9 / 8 by norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcond_fiber : ∀ z0 : Bool,
      klDiv ((condDistrib Y Z μ (toRealBit z0)).prod (condDistrib X Z μ (toRealBit z0)))
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ (toRealBit z0)) =
        ENNReal.ofReal ((1 / 27 : ℝ) * Real.log (5 ^ 15 * 2 ^ 10 / 3 ^ 27)) := fun z0 ↦ by
    have h_cdY := condDistrib_map_toRealBit hY0 hZ0 measurable_toRealBit measurable_toRealBit
      toRealBit_inj z0 (hZ0_ne z0)
    have h_cdX := condDistrib_map_toRealBit hX0 hZ0 measurable_toRealBit measurable_toRealBit
      toRealBit_inj z0 (hZ0_ne z0)
    have h_cdYX := condDistrib_map_toRealBit (A := fun ω ↦ (Y0 ω, X0 ω))
      (hY0.prodMk hX0) hZ0 (measurable_toRealBit.prodMap measurable_toRealBit)
      measurable_toRealBit toRealBit_inj z0 (hZ0_ne z0)
    change condDistrib Y Z μ (toRealBit z0) = (condDistrib Y0 Z0 μ z0).map toRealBit at h_cdY
    change condDistrib X Z μ (toRealBit z0) = (condDistrib X0 Z0 μ z0).map toRealBit at h_cdX
    change condDistrib (fun ω ↦ (Y ω, X ω)) Z μ (toRealBit z0) =
      (condDistrib (fun ω ↦ (Y0 ω, X0 ω)) Z0 μ z0).map (Prod.map toRealBit toRealBit) at h_cdYX
    rw [h_cdY, h_cdX, h_cdYX, Measure.map_prod_map _ _ measurable_toRealBit measurable_toRealBit,
      klDiv_map_toRealBit_prod]
    have h_cdY0 : ∀ y : Bool, condDistrib Y0 Z0 μ z0 {y} =
        ENNReal.ofReal (if y = z0 then 5 / 9 else 4 / 9) := fun y ↦ by
      rw [condDistrib_apply_of_ne_zero hZ0 hY0 z0 (hZ0_ne z0) {y}, Set.singleton_prod_singleton,
        h_law_Z0, h_law_ZY0, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      cases y <;> cases z0 <;> norm_num
    have h_cdX0 : ∀ x : Bool, condDistrib X0 Z0 μ z0 {x} =
        ENNReal.ofReal (if x = z0 then 2 / 3 else 1 / 3) := fun x ↦ by
      rw [condDistrib_apply_of_ne_zero hZ0 hX0 z0 (hZ0_ne z0) {x}, Set.singleton_prod_singleton,
        h_law_Z0, h_law_ZX0, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      cases x <;> cases z0 <;> norm_num
    have h_cdYX0 : ∀ y x : Bool, condDistrib (fun ω ↦ (Y0 ω, X0 ω)) Z0 μ z0 {(y, x)} =
        ENNReal.ofReal ((if xor y x then 1 / 3 else 2 / 3) *
          (if xor x z0 then 1 / 3 else 2 / 3)) := fun y x ↦ by
      rw [condDistrib_apply_of_ne_zero hZ0 (hY0.prodMk hX0) z0 (hZ0_ne z0) {(y, x)},
        show ({z0} ×ˢ {(y, x)} : Set (Bool × Bool × Bool)) = {(z0, y, x)} by ext ⟨a, b, c⟩; simp,
        h_law_Z0, h_law_ZYX0, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hP_sing : ∀ a b : Bool,
        ((condDistrib Y0 Z0 μ z0).prod (condDistrib X0 Z0 μ z0)) {(a, b)} =
          ENNReal.ofReal ((if a = z0 then 5 / 9 else 4 / 9) *
            (if b = z0 then 2 / 3 else 1 / 3)) := fun a b ↦ by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, h_cdY0, h_cdX0,
        ← ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
    have hQ_ne : ∀ p : Bool × Bool,
        condDistrib (fun ω ↦ (Y0 ω, X0 ω)) Z0 μ z0 {p} ≠ 0 := fun ⟨a, b⟩ ↦ by
      rw [h_cdYX0, ENNReal.ofReal_ne_zero_iff]; split_ifs <;> norm_num
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne,
      show ((condDistrib Y0 Z0 μ z0).prod (condDistrib X0 Z0 μ z0)).real Set.univ = 1 from by
        simp [measureReal_def],
      show (condDistrib (fun ω ↦ (Y0 ω, X0 ω)) Z0 μ z0).real Set.univ = 1 from by
        simp [measureReal_def], Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, measureReal_def, hP_sing, h_cdYX0]
    cases z0 <;>
    · conv_lhs => norm_num [ENNReal.toReal_ofReal]
      congr 1
      have h_lin : 1 / 27 * (10 * Real.log (5 / 6) + 5 * Real.log (5 / 3) +
          (8 * Real.log (4 / 3) + 4 * Real.log (2 / 3))) =
          (1 / 27 : ℝ) * Real.log (5 ^ 15 * 2 ^ 10 / 3 ^ 27) := by
        rw [← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
          ← Real.log_rpow (by norm_num), ← Real.log_rpow (by norm_num),
          ← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) (by positivity),
          ← Real.log_mul (by positivity) (by positivity)]
        norm_num
      rw [← h_lin]; ring
  have hcond_total : (∫⁻ z, klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
      (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z) ∂(μ.map Z)) =
      ENNReal.ofReal ((1 / 27 : ℝ) * Real.log (5 ^ 15 * 2 ^ 10 / 3 ^ 27)) := by
    have hmapZ : μ.map Z = (μ.map Z0).map toRealBit := by
      rw [Measure.map_map measurable_toRealBit hZ0]
    have hmeas_kl : Measurable (fun z : ℝ ↦
        klDiv ((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
          (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)) := by
      simpa only [Kernel.prod_apply] using Kernel.measurable_klDiv
        (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
    rw [hmapZ, lintegral_map hmeas_kl measurable_toRealBit, lintegral_fintype, Fintype.sum_bool,
      hcond_fiber false, hcond_fiber true, h_law_Z0 false, h_law_Z0 true, ← mul_add,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
  refine ⟨Bool × Bool × Bool, inferInstance, inferInstance, μ, inferInstance, Y, X, Z,
    hY, hX, hZ, ⟨hX, hmarkov⟩, hL_XY ▸ ENNReal.ofReal_ne_top, hL_ZY ▸ ENNReal.ofReal_ne_top,
    ?_, ?_, ?_⟩
  · rw [hL_XY, ENNReal.ofReal_pos]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [hL_ZY, ENNReal.ofReal_pos]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  · rw [hcond_total, hL_XY, hL_ZY,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))),
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))]
    intro heq
    have hexp := congrArg (fun r ↦ Real.exp (54 * r)) heq
    have h54_l : (54 : ℝ) * ((1 / 27 : ℝ) * Real.log (5 ^ 15 * 2 ^ 10 / 3 ^ 27)) =
        (2 : ℕ) * Real.log (5 ^ 15 * 2 ^ 10 / 3 ^ 27) := by ring_nf
    have h54_r : (54 : ℝ) * ((1 / 2 : ℝ) * Real.log (9 / 8) - (1 / 2 : ℝ) * Real.log (81 / 80)) =
        (27 : ℕ) * Real.log (10 / 9) := by
      rw [show (54 : ℝ) * ((1 / 2 : ℝ) * Real.log (9 / 8) - (1 / 2 : ℝ) * Real.log (81 / 80)) =
          (27 : ℝ) * (Real.log (9 / 8) - Real.log (81 / 80)) by ring,
        ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [h54_l, h54_r, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    norm_num at hexp

end Papers.arxiv_2505_24117
