module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Dinh, Miguel A. Goberna, Michel
   Volle, "Primal and Dual Characterizations for Farkas type Lemmas in Terms of Closedness
   Criteria", arXiv:2503.04226 (v1), https://arxiv.org/abs/2503.04226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04226.PrimalClosedness

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Perturbation Functions and Epigraphical Projections for Primal Farkas Lemmas

This module develops the perturbation-function reformulations and epigraphical-projection
identities for the full perturbation function $F$ and reduced perturbation function $F_0$ from
Section 2 of Nguyen Dinh, Miguel A. Goberna, and Michel Volle, *Primal and Dual Characterizations
for Farkas type Lemmas in Terms of Closedness Criteria* (`arXiv:2503.04226v1`), stated on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_04226.farkasPrimal_iff_perturbationF`,
  `Papers.arxiv_2503_04226.farkasDual_iff_perturbationF`,
  `Papers.arxiv_2503_04226.mem_primalSetF_iff_exists_perturbationF_le`,
  `Papers.arxiv_2503_04226.convex_epigraph_perturbationF`: perturbation-function reformulations
  of $(\mathcal{A})$ and $(\mathcal{B})$, epigraphical projection onto $\mathcal{F}$, and
  epigraph convexity of $F$.
- `Papers.arxiv_2503_04226.convex_epigraph_perturbationF0`,
  `Papers.arxiv_2503_04226.isProperConvex_perturbationF0`,
  `Papers.arxiv_2503_04226.farkasPrimal_iff_perturbationF0`,
  `Papers.arxiv_2503_04226.farkasSimpleDual_iff_perturbationF0`,
  `Papers.arxiv_2503_04226.farkasSimpleDual_iff_exists_perturbationF0`: proper convexity of
  $F_0$ and perturbation characterizations of $(\mathcal{A})$ and $(\mathcal{B}_0)$.
- `Papers.arxiv_2503_04226.mem_primalSetF0_iff_exists_perturbationF0_le`,
  `Papers.arxiv_2503_04226.primalSetF0_eq_iUnion_add`,
  `Papers.arxiv_2503_04226.nonempty_primalSetF0`,
  `Papers.arxiv_2503_04226.convex_primalSetF0`,
  `Papers.arxiv_2503_04226.convex_smul_Ici_primalSetF0`,
  `Papers.arxiv_2503_04226.farkasPrimal_iff_notMem_smul_Ici_primalSetF0`: epigraphical
  projection, Minkowski-sum representation, nonemptiness, convexity, and conic-hull
  characterization of $(\mathcal{A})$ via $\mathcal{F}_0$.

## Source correspondence

Anchored to `DGV_25_3_3.tex` (`arXiv:2503.04226v1`), Section 2
(`DGV_25_3_3.tex:1314–1386`):

- `farkasPrimal_iff_perturbationF`, `farkasDual_iff_perturbationF`,
  `mem_primalSetF_iff_exists_perturbationF_le`, `convex_epigraph_perturbationF`,
  `convex_epigraph_perturbationF0`, `isProperConvex_perturbationF0`,
  `farkasPrimal_iff_perturbationF0`, `farkasSimpleDual_iff_perturbationF0`,
  `farkasSimpleDual_iff_exists_perturbationF0`, `mem_primalSetF0_iff_exists_perturbationF0_le`,
  `primalSetF0_eq_iUnion_add`, `nonempty_primalSetF0`, `convex_primalSetF0`,
  `convex_smul_Ici_primalSetF0`, `farkasPrimal_iff_notMem_smul_Ici_primalSetF0`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_04226

open Set Topology TauCeti LocallyConvex VariationalAnalysis
open scoped Pointwise

/-! ### Internal cone-hull convexity helper -/

section Helpers

private lemma convex_smul_Ici {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) :
    Convex ℝ (Set.Ici (0 : ℝ) • S) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [Set.mem_smul] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨t₁, ht₁, s₁, hs₁, rfl⟩
  rcases hz₂ with ⟨t₂, ht₂, s₂, hs₂, rfl⟩
  have hat₁ : 0 ≤ a * t₁ := mul_nonneg ha ht₁
  have hbt₂ : 0 ≤ b * t₂ := mul_nonneg hb ht₂
  let t : ℝ := a * t₁ + b * t₂
  rcases eq_or_lt_of_le (add_nonneg hat₁ hbt₂ : 0 ≤ t) with ht0 | ht_pos
  · have ha0 : a * t₁ = 0 := by linarith
    have hb0 : b * t₂ = 0 := by linarith
    refine ⟨0, Set.mem_Ici.mpr le_rfl, s₁, hs₁, ?_⟩
    rw [zero_smul, smul_smul, smul_smul, ha0, hb0, zero_smul, zero_smul, add_zero]
  · let α : ℝ := a * t₁ / t
    let β : ℝ := b * t₂ / t
    have hα : 0 ≤ α := div_nonneg hat₁ ht_pos.le
    have hβ : 0 ≤ β := div_nonneg hbt₂ ht_pos.le
    have hαβ : α + β = 1 := by
      dsimp only [α, β]
      rw [← add_div]
      exact div_self ht_pos.ne'
    refine ⟨t, ht_pos.le, α • s₁ + β • s₂, hS hs₁ hs₂ hα hβ hαβ, ?_⟩
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    dsimp only [α, β]
    rw [mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne']

end Helpers

/-! ### Perturbation functions $F$ and $F_0$ and epigraphical projections -/

section PerturbationFunctions

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Reformulation of the primal consequence statement $(\mathcal{A})$ via the full perturbation
function $F$: $(\mathcal{A})$ holds if and only if $0 \le F(x, (0_X, 0_Y))$ for every $x \in X$. -/
theorem farkasPrimal_iff_perturbationF (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    FarkasPrimal A C D f ↔ ∀ x : X, (0 : EReal) ≤ perturbationF A C D f x (0, 0) := by
  classical
  rw [farkasPrimal_iff]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [perturbationF_zero_right]
    by_cases hx : x ∈ C ∩ A ⁻¹' D <;> simp [hx, h x]
  · simpa [perturbationF_zero_right, hx] using h x

/-- Reformulation of the dual certificate $(\mathcal{B})$ via the full perturbation function $F$
for proper convex $f$ and nonempty $C$ and $D$. -/
theorem farkasDual_iff_perturbationF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf : IsProperConvex f) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    FarkasDual A C D f ↔
      ∃ (u' : WeakDual ℝ X) (y' : WeakDual ℝ Y),
        ∀ (x : X) (uy : X × Y),
          (0 : EReal) ≤ perturbationF A C D f x uy + ((u' uy.1 + y' uy.2 : ℝ) : EReal) := by
  classical
  constructor
  · intro hDual
    obtain ⟨u', y', hlin⟩ := exists_linear_le_of_farkasDual hDual
    refine ⟨u', y', fun x uy ↦ ?_⟩
    rw [perturbationF_def]
    by_cases hmem : x ∈ C ∧ A x - uy.2 ∈ D
    · simp only [hmem, and_self, ite_true]
      by_cases hfv : f (x - uy.1) = ⊤
      · rw [hfv, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · obtain ⟨hfv_bot, hle⟩ := hlin x hmem.1 (A x - uy.2) hmem.2 (x - uy.1) hfv
        simp only [sub_sub_cancel] at hle
        rw [← EReal.coe_toReal hfv hfv_bot, ← EReal.coe_add]
        exact EReal.coe_nonneg.mpr (by linarith)
    · simp only [hmem, ite_false]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rintro ⟨u', y', hle⟩
    let v' : WeakDual ℝ X := -u' - A.weakDualMap y'
    have heq : u' + v' = -A.weakDualMap y' := by dsimp only [v']; abel
    refine farkasDual_of_forall_le hf hCne hDne heq fun x hxC v hv d hdD ↦ ?_
    have hv_top : f v ≠ ⊤ := mem_effectiveDomain_iff.mp hv
    have hspec := hle x (x - v, A x - d)
    have hd_mem : A x - (A x - d) ∈ D := by simpa using hdD
    rw [perturbationF_of_mem hxC hd_mem] at hspec
    dsimp only at hspec
    rw [sub_sub_cancel, ← EReal.coe_toReal hv_top (hf.ne_bot v), ← EReal.coe_add] at hspec
    have hreal : 0 ≤ (f v).toReal + (u' (x - v) + y' (A x - d)) := EReal.coe_nonneg.mp hspec
    have hv'x : v' x = -u' x - y' (A x) := by
      change -(u' x) - A.weakDualMap y' x = -u' x - y' (A x)
      rw [ContinuousLinearMap.weakDualMap_apply]
    rw [map_sub, map_sub] at hreal
    linarith

/-- Identification of $\mathcal{F}$ with the projection onto $X \times Y \times \mathbb{R}$ of the
epigraph of $F$ whenever $f$ avoids $-\infty$. -/
theorem mem_primalSetF_iff_exists_perturbationF_le
    {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hf_bot : ∀ v, f v ≠ ⊥) {p : X × Y × ℝ} :
    p ∈ primalSetF A C D f ↔
      ∃ x : X, perturbationF A C D f x (p.1, p.2.1) ≤ (p.2.2 : EReal) := by
  classical
  rw [mem_primalSetF_iff_of_ne_bot hf_bot]
  rcases p with ⟨u, y, r⟩
  dsimp only
  constructor
  · rintro ⟨x, hxC, d, hdD, v, hv, η, hη, hpeq⟩
    simp only [Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl, rfl⟩
    refine ⟨x, ?_⟩
    have hd_mem : A x - (A x - d) ∈ D := by simpa using hdD
    rw [perturbationF_of_mem hxC hd_mem, sub_sub_cancel]
    exact (EReal.coe_toReal (mem_effectiveDomain_iff.mp hv) (hf_bot v)).symm.le.trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  · rintro ⟨x, hle⟩
    rw [perturbationF_def] at hle
    by_cases hmem : x ∈ C ∧ A x - y ∈ D
    · simp only [hmem, and_self, ite_true] at hle
      have hv_top : f (x - u) ≠ ⊤ := ne_of_lt (hle.trans_lt (EReal.coe_lt_top r))
      rw [← EReal.coe_toReal hv_top (hf_bot (x - u))] at hle
      have hreal : (f (x - u)).toReal ≤ r := EReal.coe_le_coe_iff.mp hle
      refine ⟨x, hmem.1, A x - y, hmem.2, x - u, mem_effectiveDomain_iff.mpr hv_top,
        r - (f (x - u)).toReal, sub_nonneg.mpr hreal, ?_⟩
      ext <;> simp
    · simp only [hmem, ite_false] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top r))

/-- Convexity of the epigraph of the full perturbation function $F$ when $C$, $D$, and
$\mathrm{epi}\,f$ are convex. -/
theorem convex_epigraph_perturbationF {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf_conv : Convex ℝ (epigraph f)) :
    Convex ℝ (epigraph (fun z : X × (X × Y) ↦ perturbationF A C D f z.1 z.2)) := by
  classical
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [mem_epigraph_iff, perturbationF_def] at hq₁ hq₂ ⊢
  have hm₁ : q₁.1.1 ∈ C ∧ A q₁.1.1 - q₁.1.2.2 ∈ D := by
    by_contra hnot
    simp only [hnot, ite_false] at hq₁
    exact not_le_of_gt (EReal.coe_lt_top q₁.2) hq₁
  have hm₂ : q₂.1.1 ∈ C ∧ A q₂.1.1 - q₂.1.2.2 ∈ D := by
    by_contra hnot
    simp only [hnot, ite_false] at hq₂
    exact not_le_of_gt (EReal.coe_lt_top q₂.2) hq₂
  simp only [hm₁, hm₂, and_self, ite_true] at hq₁ hq₂
  have hC_ab : (a • q₁ + b • q₂).1.1 ∈ C := hCconv hm₁.1 hm₂.1 ha hb hab
  have hD_ab : A (a • q₁ + b • q₂).1.1 - (a • q₁ + b • q₂).1.2.2 ∈ D := by
    have heq : A (a • q₁ + b • q₂).1.1 - (a • q₁ + b • q₂).1.2.2 =
        a • (A q₁.1.1 - q₁.1.2.2) + b • (A q₂.1.1 - q₂.1.2.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
        smul_sub]
      abel
    rw [heq]
    exact hDconv hm₁.2 hm₂.2 ha hb hab
  simp only [hC_ab, hD_ab, and_self, ite_true]
  have hep₁ : (q₁.1.1 - q₁.1.2.1, q₁.2) ∈ epigraph f := mem_epigraph_iff.mpr hq₁
  have hep₂ : (q₂.1.1 - q₂.1.2.1, q₂.2) ∈ epigraph f := mem_epigraph_iff.mpr hq₂
  have hep := mem_epigraph_iff.mp (hf_conv hep₁ hep₂ ha hb hab)
  have hsub : (a • q₁ + b • q₂).1.1 - (a • q₁ + b • q₂).1.2.1 =
      a • (q₁.1.1 - q₁.1.2.1) + b • (q₂.1.1 - q₂.1.2.1) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
    abel
  rwa [hsub]

/-- Convexity of the epigraph of the reduced perturbation function $F_0$ when $C$, $D$, and
$\mathrm{epi}\,f$ are convex. -/
theorem convex_epigraph_perturbationF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf_conv : Convex ℝ (epigraph f)) :
    Convex ℝ (epigraph (fun p : X × Y ↦ perturbationF0 A C D f p.1 p.2)) := by
  have hF := convex_epigraph_perturbationF (A := A) hCconv hDconv hf_conv
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  have heq : ∀ p : X × Y, perturbationF0 A C D f p.1 p.2 =
      perturbationF A C D f p.1 (0, p.2) := by
    intro p
    rw [perturbationF0_def, perturbationF_def, sub_zero]
  rw [mem_epigraph_iff, heq] at hq₁ hq₂ ⊢
  have h1 : ((q₁.1.1, ((0 : X), q₁.1.2)), q₁.2) ∈
      epigraph (fun z : X × (X × Y) ↦ perturbationF A C D f z.1 z.2) :=
    mem_epigraph_iff.mpr hq₁
  have h2 : ((q₂.1.1, ((0 : X), q₂.1.2)), q₂.2) ∈
      epigraph (fun z : X × (X × Y) ↦ perturbationF A C D f z.1 z.2) :=
    mem_epigraph_iff.mpr hq₂
  have hcomb := mem_epigraph_iff.mp (hF h1 h2 ha hb hab)
  simpa [smul_zero] using hcomb

/-- Proper convexity of the reduced perturbation function $F_0$ when $C$ and $D$ are convex, $D$ is
nonempty, $f$ is proper convex, and $C \cap \mathrm{dom}\,f \neq \emptyset$. -/
theorem isProperConvex_perturbationF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hf : IsProperConvex f) (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    IsProperConvex (fun p : X × Y ↦ perturbationF0 A C D f p.1 p.2) := by
  classical
  rw [isProperConvex_iff]
  refine ⟨?_, ?_, convex_epigraph_perturbationF0 hCconv hDconv hf.convex_epigraph⟩
  · intro p
    rw [perturbationF0_def]
    by_cases hmem : p.1 ∈ C ∧ A p.1 - p.2 ∈ D <;> simp [hmem, hf.ne_bot p.1]
  · rcases hCdom with ⟨x₀, hx₀C, hx₀dom⟩
    rcases hDne with ⟨d₀, hd₀⟩
    refine ⟨(x₀, A x₀ - d₀), ?_⟩
    rw [perturbationF0_def]
    simp [hx₀C, hd₀, mem_effectiveDomain_iff.mp hx₀dom]

/-- Reformulation of the primal consequence statement $(\mathcal{A})$ via the reduced perturbation
function $F_0$: $(\mathcal{A})$ holds if and only if $0 \le F_0(x, 0_Y)$ for every $x \in X$. -/
theorem farkasPrimal_iff_perturbationF0 (A : X →L[ℝ] Y) (C : Set X) (D : Set Y) (f : X → EReal) :
    FarkasPrimal A C D f ↔ ∀ x : X, (0 : EReal) ≤ perturbationF0 A C D f x 0 := by
  classical
  rw [farkasPrimal_iff_perturbationF]
  refine forall_congr' fun x ↦ ?_
  rw [perturbationF0_zero_right, perturbationF_zero_right]

/-- Reformulation of the reduced dual certificate $(\mathcal{B}_0)$ via the perturbation function
$F_0$ with $\lambda \in \beta(D)$ whenever $f$ avoids $-\infty$. -/
theorem farkasSimpleDual_iff_perturbationF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    FarkasSimpleDual A C D f ↔
      ∃ y' ∈ barrierCone (TauCeti.weakDualPairing ℝ Y).flip D,
        ∀ (x : X) (y : Y),
          (0 : EReal) ≤ perturbationF0 A C D f x y + ((y' y : ℝ) : EReal) := by
  classical
  rw [farkasSimpleDual_def]
  refine exists_congr fun y' ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hy' x y
    rw [perturbationF0_def]
    by_cases hmem : x ∈ C ∧ A x - y ∈ D
    · simp only [hmem, and_self, ite_true]
      by_cases hfx : f x = ⊤
      · rw [hfx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      · have h1 : ((y' (A x - y) : ℝ) : EReal) ≤
            supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' := by
          simpa [TauCeti.weakDualPairing_flip_apply] using
            le_supportFun (TauCeti.weakDualPairing ℝ Y).flip hmem.2 y'
        have h2 := h1.trans (hy' x hmem.1)
        rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_add] at h2 ⊢
        have hreal := EReal.coe_le_coe_iff.mp h2
        rw [map_sub] at hreal
        exact EReal.coe_nonneg.mpr (by linarith)
    · simp only [hmem, ite_false]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · intro hy' x hxC
    by_cases hfx : f x = ⊤
    · rw [hfx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    · rw [supportFun_le_iff]
      intro d hdD
      have hspec := hy' x (A x - d)
      have hd_mem : A x - (A x - d) ∈ D := by simpa using hdD
      rw [perturbationF0_def] at hspec
      simp only [hxC, hd_mem, and_self, ite_true] at hspec
      rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_add] at hspec ⊢
      have hreal := EReal.coe_nonneg.mp hspec
      rw [map_sub] at hreal
      rw [TauCeti.weakDualPairing_flip_apply]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Unconstrained-multiplier perturbation characterization of $(\mathcal{B}_0)$ when $f$ avoids
$-\infty$ and $C \cap \mathrm{dom}\,f \neq \emptyset$: any $y'$ satisfying
$0 \le F_0(x, y) + \langle y', y \rangle$ automatically lies in $\beta(D)$. -/
theorem farkasSimpleDual_iff_exists_perturbationF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    FarkasSimpleDual A C D f ↔
      ∃ y' : WeakDual ℝ Y,
        ∀ (x : X) (y : Y),
          (0 : EReal) ≤ perturbationF0 A C D f x y + ((y' y : ℝ) : EReal) := by
  classical
  rw [farkasSimpleDual_iff_perturbationF0 hf_bot]
  refine ⟨fun ⟨y', _, hy'⟩ ↦ ⟨y', hy'⟩, fun ⟨y', hy'⟩ ↦ ⟨y', ?_, hy'⟩⟩
  rcases hCdom with ⟨x₀, hx₀C, hx₀dom⟩
  have hx₀_top : f x₀ ≠ ⊤ := mem_effectiveDomain_iff.mp hx₀dom
  rw [mem_barrierCone_iff]
  have hle : supportFun (TauCeti.weakDualPairing ℝ Y).flip D y' ≤
      (((f x₀).toReal + y' (A x₀) : ℝ) : EReal) := by
    rw [supportFun_le_iff]
    intro d hdD
    have hspec := hy' x₀ (A x₀ - d)
    have hd_mem : A x₀ - (A x₀ - d) ∈ D := by simpa using hdD
    rw [perturbationF0_def] at hspec
    simp only [hx₀C, hd_mem, and_self, ite_true] at hspec
    rw [← EReal.coe_toReal hx₀_top (hf_bot x₀), ← EReal.coe_add] at hspec
    have hreal := EReal.coe_nonneg.mp hspec
    rw [map_sub] at hreal
    rw [TauCeti.weakDualPairing_flip_apply]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

/-- Identification of $\mathcal{F}_0$ with the projection onto $Y \times \mathbb{R}$ of the
epigraph of $F_0$ whenever $f$ avoids $-\infty$. -/
theorem mem_primalSetF0_iff_exists_perturbationF0_le {A : X →L[ℝ] Y} {C : Set X} {D : Set Y}
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) {p : Y × ℝ} :
    p ∈ primalSetF0 A C D f ↔ ∃ x : X, perturbationF0 A C D f x p.1 ≤ (p.2 : EReal) := by
  classical
  rw [mem_primalSetF0_iff_of_ne_bot hf_bot]
  rcases p with ⟨y, r⟩
  dsimp only
  constructor
  · rintro ⟨x, ⟨hxC, hxdom⟩, d, hdD, η, hη, hpeq⟩
    simp only [Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨rfl, rfl⟩
    refine ⟨x, ?_⟩
    have hd_mem : A x - (A x - d) ∈ D := by simpa using hdD
    rw [perturbationF0_def]
    simp only [hxC, hd_mem, and_self, ite_true]
    exact (EReal.coe_toReal (mem_effectiveDomain_iff.mp hxdom) (hf_bot x)).symm.le.trans
      (EReal.coe_le_coe_iff.mpr (by linarith))
  · rintro ⟨x, hle⟩
    rw [perturbationF0_def] at hle
    by_cases hmem : x ∈ C ∧ A x - y ∈ D
    · simp only [hmem, and_self, ite_true] at hle
      have hx_top : f x ≠ ⊤ := ne_of_lt (hle.trans_lt (EReal.coe_lt_top r))
      rw [← EReal.coe_toReal hx_top (hf_bot x)] at hle
      have hreal : (f x).toReal ≤ r := EReal.coe_le_coe_iff.mp hle
      refine ⟨x, ⟨hmem.1, mem_effectiveDomain_iff.mpr hx_top⟩, A x - y, hmem.2,
        r - (f x).toReal, sub_nonneg.mpr hreal, ?_⟩
      ext <;> simp
    · simp only [hmem, ite_false] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top r))

/-- Minkowski-sum decomposition of $\mathcal{F}_0$ whenever $f$ avoids $-\infty$. -/
theorem primalSetF0_eq_iUnion_add (A : X →L[ℝ] Y) (C : Set X) (D : Set Y)
    {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    primalSetF0 A C D f =
      (⋃ x ∈ C ∩ effectiveDomain f, {(A x, (f x).toReal)}) +
        (-D) ×ˢ Set.Ici (0 : ℝ) := by
  ext p
  rw [mem_primalSetF0_iff_of_ne_bot hf_bot, Set.mem_add]
  constructor
  · rintro ⟨x, hx, d, hdD, η, hη, rfl⟩
    refine ⟨(A x, (f x).toReal), Set.mem_biUnion hx rfl, (-d, η),
      ⟨Set.neg_mem_neg.mpr hdD, hη⟩, ?_⟩
    ext <;> simp [sub_eq_add_neg]
  · rintro ⟨q₁, hq₁, ⟨y₀, η⟩, ⟨hy₀, hη⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hq₁
    rcases hq₁ with ⟨x, hx, rfl⟩
    rw [Set.mem_neg] at hy₀
    refine ⟨x, hx, -y₀, hy₀, η, hη, ?_⟩
    ext <;> simp [sub_eq_add_neg]

/-- Nonemptiness of $\mathcal{F}_0$ when $D$ is nonempty, $f$ avoids $-\infty$, and
$C \cap \mathrm{dom}\,f \neq \emptyset$. -/
theorem nonempty_primalSetF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hDne : D.Nonempty) (hf_bot : ∀ x, f x ≠ ⊥) (hCdom : (C ∩ effectiveDomain f).Nonempty) :
    (primalSetF0 A C D f).Nonempty := by
  rcases hCdom with ⟨x₀, hx₀⟩
  rcases hDne with ⟨d₀, hd₀⟩
  refine ⟨(A x₀ - d₀, (f x₀).toReal + 0), ?_⟩
  rw [mem_primalSetF0_iff_of_ne_bot hf_bot]
  exact ⟨x₀, hx₀, d₀, hd₀, 0, le_rfl, rfl⟩

/-- Convexity of $\mathcal{F}_0$ when $C$ and $D$ are convex and $f$ is proper convex. -/
theorem convex_primalSetF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf : IsProperConvex f) :
    Convex ℝ (primalSetF0 A C D f) := by
  have hconvOn : ConvexOn ℝ {z : X | f z ≠ ⊤} (fun z ↦ (f z).toReal) := by
    refine TauCeti.convexOn_toReal ?_ hf.ne_bot
    simpa [epigraph_def] using hf.convex_epigraph
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_primalSetF0_iff_of_ne_bot hf.ne_bot] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨x₁, ⟨hx₁C, hx₁dom⟩, d₁, hd₁, η₁, hη₁, rfl⟩
  rcases hp₂ with ⟨x₂, ⟨hx₂C, hx₂dom⟩, d₂, hd₂, η₂, hη₂, rfl⟩
  have hfx_le : (f (a • x₁ + b • x₂)).toReal ≤ a * (f x₁).toReal + b * (f x₂).toReal := by
    simpa [smul_eq_mul] using
      hconvOn.2 (mem_effectiveDomain_iff.mp hx₁dom) (mem_effectiveDomain_iff.mp hx₂dom) ha hb hab
  let δ : ℝ := a * (f x₁).toReal + b * (f x₂).toReal - (f (a • x₁ + b • x₂)).toReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr hfx_le
  refine ⟨a • x₁ + b • x₂, ⟨hCconv hx₁C hx₂C ha hb hab,
    hf.convex_effectiveDomain hx₁dom hx₂dom ha hb hab⟩,
    a • d₁ + b • d₂, hDconv hd₁ hd₂ ha hb hab,
    δ + a * η₁ + b * η₂, by positivity, ?_⟩
  ext
  · simp only [Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul, smul_sub, smul_add]; abel
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, δ]; ring

/-- Convexity of the conic hull $\mathbb{R}_+\mathcal{F}_0$ in $Y \times \mathbb{R}$. -/
theorem convex_smul_Ici_primalSetF0 {A : X →L[ℝ] Y} {C : Set X} {D : Set Y} {f : X → EReal}
    (hCconv : Convex ℝ C) (hDconv : Convex ℝ D) (hf : IsProperConvex f) :
    Convex ℝ (Set.Ici (0 : ℝ) • primalSetF0 A C D f) :=
  convex_smul_Ici (convex_primalSetF0 hCconv hDconv hf)

/-- Characterization of the primal Farkas consequence statement $(\mathcal{A})$ in terms of
non-membership of $(0_Y, -1)$ in the conic hull $\mathbb{R}_+\mathcal{F}_0$ whenever $f$
avoids $-\infty$. -/
theorem farkasPrimal_iff_notMem_smul_Ici_primalSetF0 {A : X →L[ℝ] Y} {C : Set X}
    {D : Set Y} {f : X → EReal} (hf_bot : ∀ x, f x ≠ ⊥) :
    FarkasPrimal A C D f ↔
      ((0 : Y), (-1 : ℝ)) ∉ Set.Ici (0 : ℝ) • primalSetF0 A C D f := by
  rw [farkasPrimal_iff]
  constructor
  · intro hA hmem
    rw [Set.mem_smul] at hmem
    rcases hmem with ⟨θ, hθ, p, hp, hθp⟩
    rw [mem_primalSetF0_iff_of_ne_bot hf_bot] at hp
    rcases hp with ⟨x, ⟨hxC, hxdom⟩, d, hdD, η, hη, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hθp
    rcases hθp with ⟨hθy, hθr⟩
    have hθ_ne : θ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hθr; norm_num at hθr
    have hθ_pos : 0 < θ := lt_of_le_of_ne hθ hθ_ne.symm
    have hAx : A x = d := sub_eq_zero.mp ((smul_eq_zero.mp hθy).resolve_left hθ_ne)
    have hfx_nn : (0 : EReal) ≤ f x := hA x ⟨hxC, by rw [Set.mem_preimage, hAx]; exact hdD⟩
    rw [← EReal.coe_toReal (mem_effectiveDomain_iff.mp hxdom) (hf_bot x)] at hfx_nn
    have hfx_real : 0 ≤ (f x).toReal := EReal.coe_nonneg.mp hfx_nn
    linarith [mul_nonneg hθ_pos.le (by linarith : 0 ≤ (f x).toReal + η)]
  · intro hnot x ⟨hxC, hxD⟩
    by_contra hlt_not
    have hlt : f x < (0 : EReal) := lt_of_not_ge hlt_not
    have hx_top : f x ≠ ⊤ := ne_of_lt (hlt.trans (EReal.coe_lt_top 0))
    rw [← EReal.coe_toReal hx_top (hf_bot x)] at hlt
    have hfx_neg : (f x).toReal < 0 := EReal.coe_lt_coe_iff.mp hlt
    have hp : ((0 : Y), (f x).toReal) ∈ primalSetF0 A C D f := by
      rw [mem_primalSetF0_iff_of_ne_bot hf_bot]
      exact ⟨x, ⟨hxC, mem_effectiveDomain_iff.mpr hx_top⟩, A x, hxD, 0, le_rfl, by simp⟩
    let θ : ℝ := -1 / (f x).toReal
    have hθ_pos : 0 < θ := div_pos_of_neg_of_neg (by norm_num) hfx_neg
    refine hnot (Set.mem_smul.mpr ⟨θ, hθ_pos.le, ((0 : Y), (f x).toReal), hp, ?_⟩)
    ext <;> simp [θ, div_mul_cancel₀ _ hfx_neg.ne]

end PerturbationFunctions

end Papers.arxiv_2503_04226
