module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06757.CleaningNormalForm
public import Papers.arxiv_2505_06757.Rationalization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irrationality Description and Combinatorial Elimination (`arXiv:2505.06757v1`)

This module formalizes Sections 9.1–9.3 of Rachel Greenfeld and Terence Tao, *Some variants of the
periodic tiling conjecture* (`arXiv:2505.06757v1`), describing the irrationality of a normal-form
indicator structured solution via an injective map $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1},
\mathbb{R})$ (Proposition 9.1), formulating the rationalization ansatz (Section 9.2), and
eliminating the combinatorial data $A_{x_0}$ via Lemma 2.2 (Section 9.3). All declarations in this
module hold under standard Lean axioms.

## Source correspondence

* `ptc_variants.tex:1031-1067`:
  `IrrationalityData`, `exists_irrationalityData`.
* `ptc_variants.tex:1076-1125`: `IsNonDegenerate`, `EquidIndicatorCond`,
  `equidIndicatorCond_Phi`, `exists_periodic_indicator_of_rat_ansatz`.
* `ptc_variants.tex:1127-1192`: `kShift`, `S_wbax`, `S_wb`, `CombConfig`, `T_wb`,
  `Ω_wb`, `SlicedMemOmega`, `slicedMemOmega_Phi`, `exists_periodic_indicator_of_rat_hom1`.

## Formalization notes

* `ptc_variants.tex:1167`: the summation condition in $T_{w,b}((B_{x_0})_{x_0 \in
  \Sigma_{\mathrm{c}}})$ has a stray $- x$ (`(a-h)w + b w^* - x \in x_0 + q\mathbb{Z}^2`); the
  correct condition matching `ptc_variants.tex:1147` is `(a-h)w + b w^* \in x_0 + q\mathbb{Z}^2`.
-/

public section

namespace Papers.arxiv_2505_06757

/-! ### 1. Coset-Slice and Residue Helpers -/

private lemma wedge_sub_right (u v w : ℤ × ℤ) :
    wedge u (v - w) = wedge u v - wedge u w := by
  rw [wedge_apply, wedge_apply, wedge_apply]; dsimp; ring

private lemma sub_mem_boxLatticeSubgroup_iff_planarCoset (q : ℕ+) (y x₀ : ℤ × ℤ) :
    y - x₀ ∈ boxLatticeSubgroup q ↔ y ∈ planarCoset (q : ℕ) x₀ := by
  rw [mem_boxLatticeSubgroup_iff, mem_planarCoset_iff]
  refine ⟨fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ⟨(k₁, k₂), by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith [show y.1 - x₀.1 = ((q : ℕ) : ℤ) * k₁ from hk₁,
          show y.2 - x₀.2 = ((q : ℕ) : ℤ) * k₂ from hk₂]⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by
        have := congrArg Prod.fst hk; simp at this; change y.1 - x₀.1 = _; linarith⟩,
      ⟨k.2, by have := congrArg Prod.snd hk; simp at this; change y.2 - x₀.2 = _; linarith⟩⟩⟩

private lemma boxRep_spec {q : ℕ} (hq : 0 < q) (y : ℤ × ℤ) :
    fundDomProj (isFundamentalDomain_boxFundDom ⟨q, hq⟩) y ∈ boxFundDom q ∧
      y ∈ planarCoset q (fundDomProj (isFundamentalDomain_boxFundDom ⟨q, hq⟩) y) :=
  ⟨Finset.mem_coe.mp (fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q, hq⟩) y),
    (sub_mem_boxLatticeSubgroup_iff_planarCoset ⟨q, hq⟩ y _).mp
      (sub_fundDomProj_mem (isFundamentalDomain_boxFundDom ⟨q, hq⟩) y)⟩

private lemma boxRep_eq {q : ℕ} (hq : 0 < q) {y x₀ : ℤ × ℤ} (hx₀ : x₀ ∈ boxFundDom q)
    (hy : y ∈ planarCoset q x₀) : fundDomProj (isFundamentalDomain_boxFundDom ⟨q, hq⟩) y = x₀ :=
  (fundDomProj_eq_iff (isFundamentalDomain_boxFundDom ⟨q, hq⟩)).mpr
    ⟨Finset.mem_coe.mpr hx₀, (sub_mem_boxLatticeSubgroup_iff_planarCoset ⟨q, hq⟩ y x₀).mpr hy⟩

private lemma same_lineCoset_iff_wedge_eq {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) (x₁ x₂ : ℤ × ℤ) :
    (∃ k : ℤ, x₁ - x₂ = k • w) ↔ wedge w x₁ = wedge w x₂ :=
  ⟨fun ⟨k, hk⟩ ↦ by
      have h1 : wedge w (x₁ - x₂) = 0 := by rw [hk, wedge_zsmul_right, wedge_self, mul_zero]
      rw [wedge_sub_right] at h1; linarith,
    fun heq ↦ by
      have hcr := planar_cramer hw (x₁ - x₂)
      rw [wedge_sub_right, heq, sub_self, zero_smul, zero_sub, ← neg_smul] at hcr
      exact ⟨-wedge (dualVec w) (x₁ - x₂), hcr⟩⟩

private lemma cosetSlice_eq_of_wedge_eq {R : Type*} [Semiring R] (f : (ℤ × ℤ) →₀ R) {w : ℤ × ℤ}
    (hw : IsPrimitivePlanar w) {x₁ x₂ : ℤ × ℤ} (h : wedge w x₁ = wedge w x₂) :
    cosetSlice f w x₁ = cosetSlice f w x₂ := by
  ext y; simp only [cosetSlice_apply]
  have hiff : (∃ k : ℤ, y - x₁ = k • w) ↔ (∃ k : ℤ, y - x₂ = k • w) := by
    rw [same_lineCoset_iff_wedge_eq hw, same_lineCoset_iff_wedge_eq hw, h]
  by_cases h1 : ∃ k : ℤ, y - x₁ = k • w
  · simp only [h1, hiff.mp h1, ↓reduceIte]
  · simp only [h1, mt hiff.mpr h1, ↓reduceIte]

private lemma sum_cosetSlice_wedge_eq {R : Type*} [Semiring R]
    (f : (ℤ × ℤ) →₀ R) {w : ℤ × ℤ} (hw : IsPrimitivePlanar w) :
    ∑ r ∈ f.support.image (wedge w), cosetSlice f w (r • dualVec w) = f := by
  classical
  ext y
  have hsum : ∀ s : Finset ℤ, (∑ r ∈ s, cosetSlice f w (r • dualVec w)) y =
      ∑ r ∈ s, cosetSlice f w (r • dualVec w) y := fun s ↦ by
    induction s using Finset.induction_on with | empty => simp | insert _ _ h _ => simp [h]
  rw [hsum]
  by_cases hy : y ∈ f.support
  · rw [Finset.sum_eq_single (wedge w y)]
    · have hcos : ∃ k : ℤ, y - wedge w y • dualVec w = k • w := by
        rw [same_lineCoset_iff_wedge_eq hw, wedge_zsmul_right, wedge_dualVec hw, mul_one]
      rw [cosetSlice_apply]; simp only [hcos, ↓reduceIte]
    · intro r _ hne
      have hncos : ¬ ∃ k : ℤ, y - r • dualVec w = k • w := by
        rw [same_lineCoset_iff_wedge_eq hw, wedge_zsmul_right, wedge_dualVec hw, mul_one]
        exact hne.symm
      rw [cosetSlice_apply]; simp only [hncos, ↓reduceIte]
    · exact fun hnot ↦ absurd (Finset.mem_image_of_mem _ hy) hnot
  · have hf0 : f y = 0 := Finsupp.notMem_support_iff.mp hy
    rw [hf0]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [cosetSlice_apply]; split_ifs <;> [exact hf0; rfl]

/-- Helper embedding $\mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{Q}) \to
\mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$ induced by $\mathbb{Q} \hookrightarrow \mathbb{R}$. -/
noncomputable def hom1RatToReal {d : ℕ} (ΦQ : Hom1 d ℚ) : Hom1 d ℝ :=
  (hom1Equiv d ℝ).symm (fun i ↦ (ΦQ.1 (Pi.single i.succ 1) : ℝ))

@[simp] lemma hom1RatToReal_apply {d : ℕ} (ΦQ : Hom1 d ℚ) (v : Fin (d + 1) → ℚ) :
    (hom1RatToReal ΦQ).1 v = (ΦQ.1 v : ℝ) := hom1_ratCast_apply ΦQ v

private lemma rat_cast_fract (r : ℚ) : ((Int.fract r : ℚ) : ℝ) = Int.fract (r : ℝ) := by
  simp only [Int.fract, Rat.cast_sub, Rat.cast_intCast, Rat.floor_cast]

private lemma linearIndependent_scale_shift_real {α β : ℝ} {k : ℕ} (hk : 0 < k) (m₀ : ℤ)
    (hli : LinearIndependent ℚ ![α, β, (1 : ℝ)]) :
    LinearIndependent ℚ ![(k : ℝ) * α, α * (m₀ : ℝ) + β, (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc
  have hc0 := hli ![(k : ℚ) * c 0 + (m₀ : ℚ) * c 1, c 1, c 2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, Rat.cast_add, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_intCast] at hc ⊢; linarith)
  have hck : (k : ℚ) * c 0 = 0 := by
    have h0 := hc0 0; simp only [Matrix.cons_val_zero] at h0
    rw [show c 1 = 0 from hc0 1, mul_zero, add_zero] at h0; exact h0
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hck).resolve_left (Nat.cast_ne_zero.mpr hk.ne')
  · exact hc0 1
  · exact hc0 2

/-- Canonical integer-to-`Fin q` residue map $n \mapsto n \bmod q$ for $q > 0$. -/
def intModFin {q : ℕ} (hq : 0 < q) (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have h1 := Int.emod_nonneg n hq'.ne'
    have h2 := Int.emod_lt_of_pos n hq'
    omega⟩

private lemma intModFin_add_mul {q : ℕ} (hq : 0 < q) (n k : ℤ) :
    intModFin hq (n + k * (q : ℤ)) = intModFin hq n := by
  ext; simp [intModFin, Int.add_mul_emod_self_right]

/-- Finite set of integers $h$ covering $\{h \in \mathbb{Z} : x + h w \in \mathrm{supp}\, f\}$
for a primitive vector $w$. -/
def hSupport (f : (ℤ × ℤ) →₀ ℤ) (w x : ℤ × ℤ) : Finset ℤ :=
  f.support.image fun z ↦ wedge (dualVec w) (x - z)

private lemma mem_hSupport_of_mem_support {f : (ℤ × ℤ) →₀ ℤ} {w x : ℤ × ℤ}
    (hw : IsPrimitivePlanar w) {h : ℤ} (hh : x + h • w ∈ f.support) :
    h ∈ hSupport f w x := by
  refine Finset.mem_image.mpr ⟨x + h • w, hh, ?_⟩
  rw [show x - (x + h • w) = (-h) • w by rw [neg_smul]; abel, wedge_zsmul_right, wedge_swap,
    wedge_dualVec hw]
  ring

private lemma convLp_cosetSlice_eq_sum_hSupport {R : Type*} [NormedField R]
    (f : (ℤ × ℤ) →₀ ℤ) {w x y : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    (φw : BoundedFun (ℤ × ℤ) R) :
    convLp (cosetSlice (f.mapRange (Int.cast : ℤ → R) Int.cast_zero) w x) φw (y + x) =
      ∑ h ∈ hSupport f w x, (f (x + h • w) : R) * φw (y - h • w) := by
  classical
  let fR := f.mapRange (Int.cast : ℤ → R) Int.cast_zero
  rw [convLp_apply]
  have hsub : (cosetSlice fR w x).support ⊆ (hSupport f w x).image (fun h ↦ x + h • w) := by
    intro z hz
    have hnz : cosetSlice fR w x z ≠ 0 := Finsupp.mem_support_iff.mp hz
    rw [cosetSlice_apply] at hnz
    split_ifs at hnz with hcos
    · obtain ⟨h, hh⟩ := hcos
      have hz_eq : z = x + h • w := eq_add_of_sub_eq' hh
      have hfz : f z ≠ 0 := fun h0 ↦ hnz (by simp [fR, h0])
      exact Finset.mem_image.mpr ⟨h, mem_hSupport_of_mem_support hw
        (Finsupp.mem_support_iff.mpr (hz_eq ▸ hfz)), hz_eq.symm⟩
    · exact absurd rfl hnz
  rw [Finset.sum_subset hsub (fun z _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, zero_mul])]
  rw [Finset.sum_image (fun h₁ _ h₂ _ heq ↦ by
    have hw0 : w ≠ 0 := (isPrimitivePlanar_iff.mp hw).1
    have hdiff : (h₁ - h₂) • w = 0 := by
      have : h₁ • w = h₂ • w := add_left_cancel heq
      rw [sub_smul, this, sub_self]
    have h0 := (smul_eq_zero.mp hdiff).resolve_right hw0
    linarith)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hcos : ∃ k : ℤ, x + h • w - x = k • w := ⟨h, by abel⟩
  simp only [cosetSlice_apply, hcos, ↓reduceIte, Finsupp.mapRange_apply,
    show y + x - (x + h • w) = y - h • w by abel]

/-! ### 2. Proposition 9.1: Describing the Irrationality -/

/-- Bundled normal-form and irrationality data from Proposition 9.1 (`\label{irrat}`,
`ptc_variants.tex:1031-1067`) at a sufficiently divisible scale $q > 0$. -/
structure IrrationalityData {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    (S' : IndicatorStructuredSolution f g A') (q : ℕ) where
  hq : 0 < q
  /-- Normal-form structure of the indicator solution at modulus $q$. -/
  nf : NormalFormAt S' q
  gTilde_int : ∀ y : ℤ × ℤ, S'.gTilde y = 0 ∨ S'.gTilde y = 1 ∨ S'.gTilde y = 2
  gTilde_periodic : ∀ y h : ℤ × ℤ, S'.gTilde (y + (q : ℤ) • h) = S'.gTilde y
  φ_periodic : ∀ w ∈ S'.W, IsDirPeriodic (q • w) (S'.φ w : ℤ × ℤ → ℝ)
  /-- Chosen active direction $w_{x_0} \in W$ for each combinatorial coset
  $x_0 \in \Sigma_{\mathrm{c}}$. -/
  combDir : (ℤ × ℤ) → (ℤ × ℤ)
  combDir_mem : ∀ x₀ ∈ nf.combCosets, combDir x₀ ∈ S'.W
  combDir_01 : ∀ x₀ ∈ nf.combCosets, ∀ y ∈ planarCoset q x₀,
    S'.φ (combDir x₀) y = 0 ∨ S'.φ (combDir x₀) y = 1
  combDir_other_zero : ∀ x₀ ∈ nf.combCosets, ∀ w ∈ S'.W, w ≠ combDir x₀ →
    ∀ y ∈ planarCoset q x₀, S'.φ w y = 0
  combDir_gTilde : ∀ x₀ ∈ nf.combCosets, ∀ y ∈ planarCoset q x₀, S'.gTilde y = 1
  /-- Chosen 3-element active set $W_{x_0,\mathrm{e}} \subseteq W$ for each equidistributed
  coset. -/
  equidDirs : (ℤ × ℤ) → Finset (ℤ × ℤ)
  equidDirs_sub : ∀ x₀ ∈ nf.equidCosets, equidDirs x₀ ⊆ S'.W
  equidDirs_card : ∀ x₀ ∈ nf.equidCosets, (equidDirs x₀).card = 3
  equidDirs_other_zero : ∀ x₀ ∈ nf.equidCosets, ∀ w ∈ S'.W, w ∉ equidDirs x₀ →
    ∀ y ∈ planarCoset q x₀, S'.φ w y = 0
  equidDirs_gTilde : ∀ x₀ ∈ nf.equidCosets, ∀ y ∈ planarCoset q x₀, S'.gTilde y = 2
  /-- Dimension $d \ge 0$ of the irrationality span $\Gamma / \mathbb{Q}$. -/
  d : ℕ
  /-- Injective $\mathbb{Q}$-linear map $\Phi \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{R})$. -/
  Φ : Hom1 d ℝ
  Φ_injective : Function.Injective Φ.1
  /-- Integer slope vector $\overline{\alpha}_{w,x_0} \in \mathbb{Z}^{d+1}$. -/
  αBar : (ℤ × ℤ) → (ℤ × ℤ) → (Fin (d + 1) → ℤ)
  /-- Rational phase vector $\overline{\beta}_{w,x_0} \in \mathbb{Q}^{d+1}$. -/
  βBar : (ℤ × ℤ) → (ℤ × ℤ) → (Fin (d + 1) → ℚ)
  equid_linIndep : ∀ x₀ ∈ nf.equidCosets, ∀ w ∈ equidDirs x₀,
    LinearIndependent ℚ ![fun i ↦ (αBar w x₀ i : ℚ), βBar w x₀, Pi.single 0 1]
  equid_φ_eq : ∀ x₀ ∈ nf.equidCosets, ∀ w ∈ equidDirs x₀, ∀ y ∈ planarCoset q x₀,
    S'.φ w y = Int.fract (Φ.1 (fun i ↦ (αBar w x₀ i : ℚ)) *
      (wedge w ((y - x₀).1 / (q : ℤ), (y - x₀).2 / (q : ℤ)) : ℝ) + Φ.1 (βBar w x₀))
  /-- Lifted $q\mathbb{Z}^2$-periodic slice $\overline{g}_{w, x + \langle w \rangle}$. -/
  gBar : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → (Fin (d + 1) → ℚ)
  gBar_periodic : ∀ w ∈ S'.W, ∀ x y h : ℤ × ℤ, gBar w x (y + (q : ℤ) • h) = gBar w x y
  gBar_coset : ∀ w ∈ S'.W, ∀ x₁ x₂ : ℤ × ℤ, wedge w x₁ = wedge w x₂ → gBar w x₁ = gBar w x₂
  gBar_eq : ∀ w ∈ S'.W, ∀ x y : ℤ × ℤ,
    Φ.1 (gBar w x y) =
      convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) w x) (S'.φ w) y
  gBar_sum : ∀ y : ℤ × ℤ,
    (g y : ℚ) • Pi.single 0 (1 : ℚ) =
      (∑ z ∈ f.support, (f z : ℚ) * (⌊S'.gTilde (y - z)⌋ : ℚ)) • Pi.single 0 (1 : ℚ) -
        ∑ w ∈ S'.W, ∑ r ∈ f.support.image (wedge w), gBar w (r • dualVec w) y

private lemma floor_gTilde_cast {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'}
    (hgT : ∀ y : ℤ × ℤ, S'.gTilde y = 0 ∨ S'.gTilde y = 1 ∨ S'.gTilde y = 2) (y : ℤ × ℤ) :
    ((⌊S'.gTilde y⌋ : ℤ) : ℝ) = S'.gTilde y := by
  rcases hgT y with h | h | h <;> rw [h] <;> norm_num

/-- Proposition 9.1 (`\label{irrat}`, `ptc_variants.tex:1031-1067`): every planar indicator tiling
$f * \mathbf{1}_A = g$ with $f \neq 0$ and $g$ periodic admits an indicator structured solution in
normal form together with `IrrationalityData S' q` for all sufficiently divisible $q$. -/
theorem exists_irrationalityData
    {f : (ℤ × ℤ) →₀ ℤ} (hf : f ≠ 0) {g : BoundedFun (ℤ × ℤ) ℤ}
    (hg : g ∈ periodicSubgroup (ℤ × ℤ) ℤ) {A : Set (ℤ × ℤ)}
    (hsol : convLp f (indicatorLp (ℤ × ℤ) ℤ A) = g) :
    ∃ (A' : Set (ℤ × ℤ)) (S' : IndicatorStructuredSolution f g A'),
      EventuallyDivisible fun q ↦ Nonempty (IrrationalityData S' q) := by
  classical
  obtain ⟨A', S', hgT_012, hNF_ev⟩ := exists_normalForm_indicatorStructuredSolution hf hg hsol
  let fR : (ℤ × ℤ) →₀ ℝ := f.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero
  -- Combine normal form, periodicity of gTilde, φ_w, and all sliced convolutions
  have hslice_ev : EventuallyDivisible fun q ↦
      ∀ w ∈ S'.W, ∀ r ∈ f.support.image (wedge w), ∀ y h : ℤ × ℤ,
        convLp (cosetSlice fR w (r • dualVec w)) (S'.φ w) (y + (q : ℤ) • h) =
          convLp (cosetSlice fR w (r • dualVec w)) (S'.φ w) y := by
    refine EventuallyDivisible.forall_finset S'.W fun w hw ↦
      EventuallyDivisible.forall_finset (f.support.image (wedge w)) fun r _ ↦ ?_
    have hper := S'.slicing_lemma hg hw (r • dualVec w)
    have hev := isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
      (mem_periodicSubgroup_iff.mp hper)
    exact hev.mono fun q _ hq_p y z ↦ by simpa [fR, Nat.cast_smul_eq_nsmul] using hq_p y z
  obtain ⟨q₀, hq₀_pos, hq₀_spec⟩ := eventuallyDivisible_iff.mp <|
    ((hNF_ev.and (isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
      (mem_periodicSubgroup_iff.mp S'.gTilde_periodic))).and
      (EventuallyDivisible.forall_finset S'.W fun w hw ↦ S'.φ_periodic w hw)).and hslice_ev
  obtain ⟨⟨⟨⟨NF₀⟩, hgT₀_per⟩, hφ₀_per⟩, hslice₀_per⟩ := hq₀_spec q₀ hq₀_pos dvd_rfl
  -- Extract normal-form witnesses at q₀
  have hcomb₀ : ∀ x₀ : NF₀.combCosets, ∃ w₀ ∈ S'.W,
      (∀ y ∈ planarCoset q₀ x₀.1, S'.φ w₀ y = 0 ∨ S'.φ w₀ y = 1) ∧
      (∀ w ∈ S'.W, w ≠ w₀ → ∀ y ∈ planarCoset q₀ x₀.1, S'.φ w y = 0) ∧
      (∀ y ∈ planarCoset q₀ x₀.1, S'.gTilde y = 1) :=
    fun x₀ ↦ NF₀.comb_spec x₀.1 x₀.2
  choose w₀_sub hw₀_mem hw₀_01 hw₀_other hw₀_gT using hcomb₀
  have hequid₀ : ∀ x₀ : NF₀.equidCosets, ∃ Wₑ ⊆ S'.W, Wₑ.card = 3 ∧
      (∀ w ∈ S'.W, w ∉ Wₑ → ∀ y ∈ planarCoset q₀ x₀.1, S'.φ w y = 0) ∧
      (∀ w ∈ Wₑ, ∃ α β : ℝ, LinearIndependent ℚ ![α, β, (1 : ℝ)] ∧
        (∀ n m : ℤ, S'.φ w (x₀.1 + n • ((q₀ : ℤ) • w) + m • ((q₀ : ℤ) • dualVec w)) =
          Int.fract (α * (m : ℝ) + β)) ∧
        (∀ y ∈ planarCoset q₀ x₀.1,
          S'.φ w y = Int.fract
            (α * (wedge w ((y - x₀.1).1 / (q₀ : ℤ), (y - x₀.1).2 / (q₀ : ℤ)) : ℝ) + β))) :=
    fun x₀ ↦ (NF₀.equid_spec x₀.1 x₀.2).2
  choose Wₑ₀ hWₑ₀_sub hWₑ₀_card hWₑ₀_other hWₑ₀_ex using hequid₀
  let pairs₀ : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    NF₀.equidCosets.attach.biUnion fun x₀ ↦ (Wₑ₀ x₀).image fun w ↦ (w, x₀.1)
  have hpairs₀_ex : ∀ p : pairs₀, ∃ α β : ℝ, LinearIndependent ℚ ![α, β, (1 : ℝ)] ∧
      (∀ n m : ℤ, S'.φ p.1.1 (p.1.2 + n • ((q₀ : ℤ) • p.1.1) +
        m • ((q₀ : ℤ) • dualVec p.1.1)) = Int.fract (α * (m : ℝ) + β)) ∧
      (∀ y ∈ planarCoset q₀ p.1.2,
        S'.φ p.1.1 y = Int.fract
          (α * (wedge p.1.1 ((y - p.1.2).1 / (q₀ : ℤ), (y - p.1.2).2 / (q₀ : ℤ)) : ℝ) + β)) := by
    rintro ⟨⟨w, x₀⟩, hp⟩
    obtain ⟨x₀', -, hw'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨w', hw'W, hpair⟩ := Finset.mem_image.mp hw'
    cases hpair
    exact hWₑ₀_ex x₀' w hw'W
  choose α₀ β₀ hli₀ hfr₀_basis hfr₀_coset using hpairs₀_ex
  -- Build finite-dimensional ℚ-subspace Γ ≤ ℝ generated by 1 and all α₀, β₀
  let S_gen : Finset ℝ :=
    insert (1 : ℝ) (pairs₀.attach.image α₀ ∪ pairs₀.attach.image β₀)
  let Γ : Submodule ℚ ℝ := Submodule.span ℚ (S_gen : Set ℝ)
  have h1_mem_Γ : (1 : ℝ) ∈ Γ := Submodule.subset_span (Finset.mem_insert_self 1 _)
  have hα₀_mem_Γ (p : pairs₀) : α₀ p ∈ Γ := Submodule.subset_span <|
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem α₀ (Finset.mem_attach _ p)))
  have hβ₀_mem_Γ (p : pairs₀) : β₀ p ∈ Γ := Submodule.subset_span <|
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem β₀ (Finset.mem_attach _ p)))
  have : Module.Finite ℚ Γ := Module.Finite.span_of_finite ℚ S_gen.finite_toSet
  let v₀ : Γ := ⟨1, h1_mem_Γ⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
  let L₀ : Submodule ℚ Γ := Submodule.span ℚ {v₀}
  obtain ⟨L₁, hcompl⟩ := Submodule.exists_isCompl L₀
  have : Module.Finite ℚ L₁ := Module.Finite.of_injective L₁.subtype Subtype.val_injective
  let d : ℕ := Module.finrank ℚ L₁
  let bL₁ : Module.Basis (Fin d) ℚ L₁ := Module.finBasis ℚ L₁
  let Φ : Hom1 d ℝ := (hom1Equiv d ℝ).symm (fun i ↦ ((bL₁ i : L₁) : Γ).1)
  have hΦ_apply_sub (v : Fin (d + 1) → ℚ) :
      Φ.1 v = (v 0 • v₀ + ∑ i : Fin d, v i.succ • ((bL₁ i : L₁) : Γ)).1 := by
    rw [show Φ.1 v = (v 0 : ℝ) + ∑ i : Fin d, (v i.succ : ℝ) * ((bL₁ i : L₁) : Γ).1 from
      hom1Equiv_symm_apply _ v]
    change (v 0 : ℝ) + ∑ i : Fin d, (v i.succ : ℝ) * ((bL₁ i : L₁) : Γ).1 =
      Γ.subtype (v 0 • v₀ + ∑ i : Fin d, v i.succ • ((bL₁ i : L₁) : Γ))
    rw [map_add, map_sum, LinearMap.map_smul]
    simp only [Submodule.coe_subtype, v₀, Rat.smul_def, mul_one, LinearMap.map_smul]
  have hΦ_inj : Function.Injective Φ.1 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsub : v 0 • v₀ + ∑ i : Fin d, v i.succ • ((bL₁ i : L₁) : Γ) = 0 :=
      Subtype.ext ((hΦ_apply_sub v).symm.trans hv)
    have hmem0 : v 0 • v₀ ∈ L₀ := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hmem1 : v 0 • v₀ ∈ L₁ := by
      have heq : v 0 • v₀ = -(∑ i : Fin d, v i.succ • ((bL₁ i : L₁) : Γ)) :=
        eq_neg_of_add_eq_zero_left hsub
      rw [heq]; exact L₁.neg_mem (L₁.sum_mem fun i _ ↦ L₁.smul_mem _ (bL₁ i).2)
    have h0 : v 0 • v₀ = 0 :=
      (Submodule.mem_bot ℚ).mp (hcompl.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨hmem0, hmem1⟩)
    have hv0 : v 0 = 0 := (smul_eq_zero.mp h0).resolve_right hv₀_ne
    rw [hv0, zero_smul, zero_add] at hsub
    have hL1_zero : ∑ i : Fin d, v i.succ • bL₁ i = 0 := by
      apply Subtype.ext
      change L₁.subtype (∑ i : Fin d, v i.succ • bL₁ i) = 0
      rw [map_sum]
      simpa only [LinearMap.map_smul, Submodule.coe_subtype] using hsub
    have hvi : ∀ i : Fin d, v i.succ = 0 :=
      Fintype.linearIndependent_iff.mp bL₁.linearIndependent _ hL1_zero
    ext j; exact Fin.cases hv0 hvi j
  have hΓ_sub_range : ∀ r : ℝ, r ∈ Γ → ∃ v : Fin (d + 1) → ℚ, Φ.1 v = r := by
    intro r hr
    have hmem : (⟨r, hr⟩ : Γ) ∈ L₀ ⊔ L₁ := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u₀, hu₀, u₁, hu₁, hu_eq⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hu₀
    let c : Fin d → ℚ := bL₁.repr ⟨u₁, hu₁⟩
    refine ⟨Fin.cons (α := fun _ ↦ ℚ) c₀ c, ?_⟩
    rw [hΦ_apply_sub, Fin.cons_zero]
    have hsum1 : ∑ i : Fin d, Fin.cons (α := fun _ ↦ ℚ) c₀ c i.succ • ((bL₁ i : L₁) : Γ) = u₁ := by
      have hrepr := bL₁.sum_repr ⟨u₁, hu₁⟩
      have hval := congrArg L₁.subtype hrepr
      rw [map_sum] at hval
      simpa only [c, Fin.cons_succ, LinearMap.map_smul, Submodule.coe_subtype] using hval
    rw [hsum1, hc₀, hu_eq]
  -- Every S'.φ w y lies in Γ
  have hφ_mem_Γ : ∀ w ∈ S'.W, ∀ y : ℤ × ℤ, S'.φ w y ∈ Γ := by
    intro w hw y
    set x₀ := fundDomProj (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩) y
    have hx₀_dom := (boxRep_spec hq₀_pos y).1
    have hy_cos := (boxRep_spec hq₀_pos y).2
    have hmem : x₀ ∈ NF₀.combCosets ∪ NF₀.equidCosets ∪ NF₀.zeroCosets :=
      NF₀.union_eq.symm ▸ hx₀_dom
    rcases Finset.mem_union.mp hmem with hce | hz
    · rcases Finset.mem_union.mp hce with hc | he
      · by_cases heq : w = w₀_sub ⟨x₀, hc⟩
        · subst heq
          rcases hw₀_01 ⟨x₀, hc⟩ y hy_cos with h0 | h1
          · rw [h0]; exact Γ.zero_mem
          · rw [h1]; exact h1_mem_Γ
        · rw [hw₀_other ⟨x₀, hc⟩ w hw heq y hy_cos]; exact Γ.zero_mem
      · by_cases hwe : w ∈ Wₑ₀ ⟨x₀, he⟩
        · have hp : (w, x₀) ∈ pairs₀ :=
            Finset.mem_biUnion.mpr ⟨⟨x₀, he⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hwe⟩
          rw [hfr₀_coset ⟨(w, x₀), hp⟩ y hy_cos, Int.fract]
          set m : ℤ := wedge w ((y - x₀).1 / (q₀ : ℤ), (y - x₀).2 / (q₀ : ℤ))
          have h1 : α₀ ⟨(w, x₀), hp⟩ * (m : ℝ) ∈ Γ := by
            rw [mul_comm, show (m : ℝ) * α₀ ⟨(w, x₀), hp⟩ = (m : ℚ) • α₀ ⟨(w, x₀), hp⟩ by
              rw [Rat.smul_def, Rat.cast_intCast]]
            exact Γ.smul_mem _ (hα₀_mem_Γ _)
          have h2 : (⌊α₀ ⟨(w, x₀), hp⟩ * (m : ℝ) + β₀ ⟨(w, x₀), hp⟩⌋ : ℝ) ∈ Γ := by
            rw [show (⌊α₀ ⟨(w, x₀), hp⟩ * (m : ℝ) + β₀ ⟨(w, x₀), hp⟩⌋ : ℝ) =
              ((⌊α₀ ⟨(w, x₀), hp⟩ * (m : ℝ) + β₀ ⟨(w, x₀), hp⟩⌋ : ℤ) : ℚ) • (1 : ℝ) by
              rw [Rat.smul_def, Rat.cast_intCast, mul_one]]
            exact Γ.smul_mem _ h1_mem_Γ
          exact Γ.sub_mem (Γ.add_mem h1 (hβ₀_mem_Γ _)) h2
        · rw [hWₑ₀_other ⟨x₀, he⟩ w hw hwe y hy_cos]; exact Γ.zero_mem
    · rw [(NF₀.zero_spec x₀ hz).1 w hw y hy_cos]; exact Γ.zero_mem
  -- Pull back α₀, β₀, and sliced convolutions along Φ
  choose αBar₀ hαBar₀ using fun p : pairs₀ ↦ hΓ_sub_range (α₀ p) (hα₀_mem_Γ p)
  choose βBar₀ hβBar₀ using fun p : pairs₀ ↦ hΓ_sub_range (β₀ p) (hβ₀_mem_Γ p)
  have hslice_mem_Γ (w : ℤ × ℤ) (hw : w ∈ S'.W) (r : ℤ) (y : ℤ × ℤ) :
      convLp (cosetSlice fR w (r • dualVec w)) (S'.φ w) y ∈ Γ := by
    rw [convLp_apply]
    refine Γ.sum_mem fun z _ ↦ ?_
    rw [cosetSlice_apply]; split_ifs
    · rw [Finsupp.mapRange_apply, show (f z : ℝ) * S'.φ w (y - z) = (f z : ℚ) • S'.φ w (y - z) by
        rw [Rat.smul_def, Rat.cast_intCast]]
      exact Γ.smul_mem _ (hφ_mem_Γ w hw (y - z))
    · rw [zero_mul]; exact Γ.zero_mem
  choose gBar_r hgBar_r using fun (w : S'.W) (r : ℤ) (y : ℤ × ℤ) ↦
    hslice_mem_Γ w.1 w.2 r y |> hΓ_sub_range _
  let gBar (w x y : ℤ × ℤ) : Fin (d + 1) → ℚ :=
    if hw : w ∈ S'.W then gBar_r ⟨w, hw⟩ (wedge w x) y else 0
  have hgBar_eq : ∀ w ∈ S'.W, ∀ x y : ℤ × ℤ,
      Φ.1 (gBar w x y) = convLp (cosetSlice fR w x) (S'.φ w) y := by
    intro w hw x y
    have hg_def : gBar w x y = gBar_r ⟨w, hw⟩ (wedge w x) y := by simp [gBar, hw]
    rw [hg_def, hgBar_r ⟨w, hw⟩ (wedge w x) y]
    have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
    rw [cosetSlice_eq_of_wedge_eq fR hw_prim (x₁ := wedge w x • dualVec w) (x₂ := x)
      (by rw [wedge_zsmul_right, wedge_dualVec hw_prim, mul_one])]
  have hgBar_coset : ∀ w ∈ S'.W, ∀ x₁ x₂ : ℤ × ℤ, wedge w x₁ = wedge w x₂ → gBar w x₁ = gBar w x₂ :=
    fun w hw x₁ x₂ heq ↦ funext fun y ↦ by dsimp only [gBar]; simp only [hw, ↓reduceDIte]; rw [heq]
  have hgBar_per₀ : ∀ w ∈ S'.W, ∀ x y h : ℤ × ℤ, gBar w x (y + (q₀ : ℤ) • h) = gBar w x y := by
    intro w hw x y h
    apply hΦ_inj
    rw [hgBar_eq w hw, hgBar_eq w hw]
    by_cases hr : wedge w x ∈ f.support.image (wedge w)
    · have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
      rw [cosetSlice_eq_of_wedge_eq fR hw_prim (x₂ := wedge w x • dualVec w)
        (by rw [wedge_zsmul_right, wedge_dualVec hw_prim, mul_one])]
      exact hslice₀_per w hw (wedge w x) hr y h
    · have hzero : cosetSlice fR w x = 0 := by
        ext z; rw [cosetSlice_apply, Finsupp.zero_apply]; split_ifs with hcos
        · have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
          have hweq := (same_lineCoset_iff_wedge_eq hw_prim z x).mp hcos
          have hnot : z ∉ f.support := fun hz ↦ hr (Finset.mem_image.mpr ⟨z, hz, hweq⟩)
          simp [fR, Finsupp.notMem_support_iff.mp hnot]
        · rfl
      simp [hzero, convLp_zero_left]
  -- Prove \label{ge0} via injectivity of Φ
  have hgBar_sum : ∀ y : ℤ × ℤ,
      (g y : ℚ) • Pi.single 0 (1 : ℚ) =
        (∑ z ∈ f.support, (f z : ℚ) * (⌊S'.gTilde (y - z)⌋ : ℚ)) • Pi.single 0 (1 : ℚ) -
          ∑ w ∈ S'.W, ∑ r ∈ f.support.image (wedge w), gBar w (r • dualVec w) y := by
    intro y
    apply hΦ_inj
    rw [map_sub, map_smul, map_smul, Φ.2, Rat.smul_def, Rat.smul_def, mul_one, mul_one,
      map_sum, Rat.cast_intCast]
    have hsum_eq : ∑ w ∈ S'.W, Φ.1 (∑ r ∈ f.support.image (wedge w), gBar w (r • dualVec w) y) =
        ∑ w ∈ S'.W, convLp fR (S'.φ w) y := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [map_sum]
      have hinner : ∑ r ∈ f.support.image (wedge w), Φ.1 (gBar w (r • dualVec w) y) =
          ∑ r ∈ f.support.image (wedge w), convLp (cosetSlice fR w (r • dualVec w)) (S'.φ w) y :=
        Finset.sum_congr rfl fun r _ ↦ hgBar_eq w hw (r • dualVec w) y
      rw [hinner]
      have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
      have hfR_sup : fR.support = f.support := by ext z; simp [fR]
      have hfR_sum : ∑ r ∈ f.support.image (wedge w), cosetSlice fR w (r • dualVec w) = fR := by
        simpa only [hfR_sup] using sum_cosetSlice_wedge_eq fR hw_prim
      have hconv_lin : ∀ s : Finset ℤ,
          ∑ r ∈ s, convLp (cosetSlice fR w (r • dualVec w)) (S'.φ w) y =
            convLp (∑ r ∈ s, cosetSlice fR w (r • dualVec w)) (S'.φ w) y := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [convLp_zero_left]
        | @insert r s hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr, convLp_add_left, lp.coeFn_add,
            Pi.add_apply, ih]
      rw [hconv_lin, hfR_sum]
    rw [hsum_eq]
    have hconv_sum_r : ∀ (s : Finset (ℤ × ℤ)),
        convLp fR (∑ w ∈ s, S'.φ w) = ∑ w ∈ s, convLp fR (S'.φ w) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [convLp_zero_right]
      | @insert w s hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, convLp_add_right, ih]
    have hg_eq : (g y : ℝ) = convLp fR S'.gTilde y - ∑ w ∈ S'.W, convLp fR (S'.φ w) y := by
      have h := congrArg (intToRealBoundedFun (ℤ × ℤ)) S'.conv_eq
      rw [intToRealBoundedFun_convLp, S'.decomp, convLp_sub_right, hconv_sum_r] at h
      have hy := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u y) h.symm
      simpa only [intToRealBoundedFun_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum,
        Finset.sum_apply] using hy
    rw [hg_eq]; congr 1
    rw [convLp_apply]; push_cast
    have hsup : fR.support = f.support := by ext z; simp [fR]
    rw [hsup]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [fR, Finsupp.mapRange_apply, floor_gTilde_cast hgT_012]
  -- Clear denominators of all αBar₀ p
  let K : ℕ := ∏ p : pairs₀, ∏ i : Fin (d + 1), (αBar₀ p i).den
  have hK_pos : 0 < K := Finset.prod_pos fun p _ ↦ Finset.prod_pos fun i _ ↦ (αBar₀ p i).den_pos
  -- Build IrrationalityData at every multiple q = m * (K * q₀)
  refine ⟨A', S', eventuallyDivisible_iff.mpr ⟨K * q₀, Nat.mul_pos hK_pos hq₀_pos,
    fun q hq hdvd ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hq
  let k : ℕ := K * m
  have hk_pos : 0 < k := Nat.mul_pos hK_pos hm_pos
  have hq_eq : K * q₀ * m = k * q₀ := by ring
  let rep0 (y : ℤ × ℤ) : ℤ × ℤ := fundDomProj (isFundamentalDomain_boxFundDom ⟨q₀, hq₀_pos⟩) y
  have hrep0_const : ∀ x₁ y : ℤ × ℤ, y ∈ planarCoset (K * q₀ * m) x₁ → rep0 y = rep0 x₁ := by
    intro x₁ y hy
    obtain ⟨t, rfl⟩ := mem_planarCoset_iff.mp hy
    refine boxRep_eq hq₀_pos (boxRep_spec hq₀_pos x₁).1 ?_
    obtain ⟨t₀, ht₀⟩ := mem_planarCoset_iff.mp (boxRep_spec hq₀_pos x₁).2
    refine mem_planarCoset_iff.mpr ⟨t₀ + (k : ℤ) • t, ?_⟩
    have hx₁_sub : x₁ - rep0 x₁ = (q₀ : ℤ) • t₀ := sub_eq_of_eq_add' ht₀
    calc x₁ + ((K * q₀ * m : ℕ) : ℤ) • t
        = rep0 x₁ + ((x₁ - rep0 x₁) + ((K * q₀ * m : ℕ) : ℤ) • t) := by abel
      _ = rep0 x₁ + ((q₀ : ℤ) • t₀ + ((k * q₀ : ℕ) : ℤ) • t) := by rw [hx₁_sub, hq_eq]
      _ = rep0 x₁ + (q₀ : ℤ) • (t₀ + (k : ℤ) • t) := by push_cast; ext <;> simp <;> ring
  -- Lift NF₀ partition to boxFundDom (K * q₀ * m)
  let combC := (boxFundDom (K * q₀ * m)).filter fun x₁ ↦ rep0 x₁ ∈ NF₀.combCosets
  let equidC := (boxFundDom (K * q₀ * m)).filter fun x₁ ↦ rep0 x₁ ∈ NF₀.equidCosets
  let zeroC := (boxFundDom (K * q₀ * m)).filter fun x₁ ↦ rep0 x₁ ∈ NF₀.zeroCosets
  have hdisj_ce : Disjoint combC equidC :=
    Finset.disjoint_filter.mpr fun _ _ hc he ↦ Finset.disjoint_left.mp NF₀.disj_ce hc he
  have hdisj_c0 : Disjoint combC zeroC :=
    Finset.disjoint_filter.mpr fun _ _ hc h0 ↦ Finset.disjoint_left.mp NF₀.disj_c0 hc h0
  have hdisj_e0 : Disjoint equidC zeroC :=
    Finset.disjoint_filter.mpr fun _ _ he h0 ↦ Finset.disjoint_left.mp NF₀.disj_e0 he h0
  have hunion_eq : combC ∪ equidC ∪ zeroC = boxFundDom (K * q₀ * m) := by
    ext x₁; simp only [combC, equidC, zeroC, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hx₁
      have hmem : rep0 x₁ ∈ NF₀.combCosets ∪ NF₀.equidCosets ∪ NF₀.zeroCosets :=
        NF₀.union_eq.symm ▸ (boxRep_spec hq₀_pos x₁).1
      rcases Finset.mem_union.mp hmem with hce | h0
      · rcases Finset.mem_union.mp hce with hc | he
        · exact Or.inl (Or.inl ⟨hx₁, hc⟩)
        · exact Or.inl (Or.inr ⟨hx₁, he⟩)
      · exact Or.inr ⟨hx₁, h0⟩
  -- For x₁ ∈ equidC and w ∈ Wₑ₀ ⟨rep0 x₁, _⟩, define integer αBar₁ and rational βBar₁
  let mShift (w x₁ : ℤ × ℤ) : ℤ :=
    wedge w ((x₁ - rep0 x₁).1 / (q₀ : ℤ), (x₁ - rep0 x₁).2 / (q₀ : ℤ))
  have hmShift_coord : ∀ x₁ : ℤ × ℤ, ∀ w ∈ S'.W, ∀ y ∈ planarCoset (K * q₀ * m) x₁,
      wedge w ((y - rep0 x₁).1 / (q₀ : ℤ), (y - rep0 x₁).2 / (q₀ : ℤ)) =
        mShift w x₁ + (k : ℤ) *
          wedge w ((y - x₁).1 / ((K * q₀ * m : ℕ) : ℤ), (y - x₁).2 / ((K * q₀ * m : ℕ) : ℤ)) := by
    intro x₁ w _ y hy
    obtain ⟨t, rfl⟩ := mem_planarCoset_iff.mp hy
    obtain ⟨t₀, ht₀⟩ := mem_planarCoset_iff.mp (boxRep_spec hq₀_pos x₁).2
    have hq0_ne : (q₀ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_pos.ne'
    have hq_ne : ((K * q₀ * m : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h1 : (x₁ + ((K * q₀ * m : ℕ) : ℤ) • t - x₁) = ((K * q₀ * m : ℕ) : ℤ) • t := by abel
    have h2 : (x₁ - rep0 x₁) = (q₀ : ℤ) • t₀ := sub_eq_of_eq_add' ht₀
    have h3 : (x₁ + ((K * q₀ * m : ℕ) : ℤ) • t - rep0 x₁) = (q₀ : ℤ) • (t₀ + (k : ℤ) • t) := by
      calc x₁ + ((K * q₀ * m : ℕ) : ℤ) • t - rep0 x₁
          = (x₁ - rep0 x₁) + ((k * q₀ : ℕ) : ℤ) • t := by rw [hq_eq]; abel
        _ = (q₀ : ℤ) • t₀ + ((k * q₀ : ℕ) : ℤ) • t := by rw [h2]
        _ = (q₀ : ℤ) • (t₀ + (k : ℤ) • t) := by push_cast; ext <;> simp <;> ring
    have hd1 : (((((K * q₀ * m : ℕ) : ℤ) • t).1 / ((K * q₀ * m : ℕ) : ℤ)),
        ((((K * q₀ * m : ℕ) : ℤ) • t).2 / ((K * q₀ * m : ℕ) : ℤ))) = t := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        exact Int.mul_ediv_cancel_left _ hq_ne
    have hd2 : (((q₀ : ℤ) • t₀).1 / (q₀ : ℤ), ((q₀ : ℤ) • t₀).2 / (q₀ : ℤ)) = t₀ := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        exact Int.mul_ediv_cancel_left _ hq0_ne
    have hd3 : (((q₀ : ℤ) • (t₀ + (k : ℤ) • t)).1 / (q₀ : ℤ),
        ((q₀ : ℤ) • (t₀ + (k : ℤ) • t)).2 / (q₀ : ℤ)) = t₀ + (k : ℤ) • t := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        exact Int.mul_ediv_cancel_left _ hq0_ne
    simp only [mShift, h1, h2, h3, hd1, hd2, hd3, wedge_add_right, wedge_zsmul_right]
  let αBar₁ (w x₁ : ℤ × ℤ) (i : Fin (d + 1)) : ℤ :=
    if hp : (w, rep0 x₁) ∈ pairs₀ then
      (k : ℤ) / ((αBar₀ ⟨(w, rep0 x₁), hp⟩ i).den : ℤ) * (αBar₀ ⟨(w, rep0 x₁), hp⟩ i).num
    else 0
  have hαBar₁_cast : ∀ (w x₁ : ℤ × ℤ) (hp : (w, rep0 x₁) ∈ pairs₀) (i : Fin (d + 1)),
      (αBar₁ w x₁ i : ℚ) = (k : ℚ) * αBar₀ ⟨(w, rep0 x₁), hp⟩ i := by
    intro w x₁ hp i
    simp only [αBar₁, hp, ↓reduceDIte]
    set r := αBar₀ ⟨(w, rep0 x₁), hp⟩ i
    have hdvd_K : r.den ∣ K :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j ↦ (αBar₀ ⟨(w, rep0 x₁), hp⟩ j).den)
        (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun p : pairs₀ ↦ ∏ j, (αBar₀ p j).den) (Finset.mem_univ _))
    have hdvd_k : r.den ∣ k := dvd_mul_of_dvd_left hdvd_K m
    obtain ⟨u, hu⟩ := hdvd_k
    have hden_neZ : (r.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hdiv : (k : ℤ) / (r.den : ℤ) = (u : ℤ) := by
      rw [hu, Nat.cast_mul, Int.mul_ediv_cancel_left _ hden_neZ]
    rw [hdiv, hu, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm (r.den : ℚ) (u : ℚ),
      mul_assoc, mul_comm (r.den : ℚ) r, Rat.mul_den_eq_num r]
  let βBar₁ (w x₁ : ℤ × ℤ) : Fin (d + 1) → ℚ :=
    if hp : (w, rep0 x₁) ∈ pairs₀ then
      βBar₀ ⟨(w, rep0 x₁), hp⟩ + (mShift w x₁ : ℚ) • αBar₀ ⟨(w, rep0 x₁), hp⟩
    else 0
  have hΦ_α₁ (w x₁ : ℤ × ℤ) (hp : (w, rep0 x₁) ∈ pairs₀) :
      Φ.1 (fun i ↦ (αBar₁ w x₁ i : ℚ)) = (k : ℝ) * α₀ ⟨(w, rep0 x₁), hp⟩ := by
    have hfun : (fun i ↦ (αBar₁ w x₁ i : ℚ)) = (k : ℚ) • αBar₀ ⟨(w, rep0 x₁), hp⟩ :=
      funext fun i ↦ hαBar₁_cast w x₁ hp i
    rw [hfun, LinearMap.map_smul, hαBar₀, Rat.smul_def, Rat.cast_natCast]
  have hΦ_β₁ (w x₁ : ℤ × ℤ) (hp : (w, rep0 x₁) ∈ pairs₀) :
      Φ.1 (βBar₁ w x₁) = α₀ ⟨(w, rep0 x₁), hp⟩ * (mShift w x₁ : ℝ) + β₀ ⟨(w, rep0 x₁), hp⟩ := by
    simp only [βBar₁, hp, ↓reduceDIte, map_add, LinearMap.map_smul, hβBar₀, hαBar₀,
      Rat.smul_def, Rat.cast_intCast]; ring
  have hequid_fr : ∀ (x₁ : ℤ × ℤ) (hx₁ : x₁ ∈ equidC),
      ∀ w ∈ Wₑ₀ ⟨rep0 x₁, (Finset.mem_filter.mp hx₁).2⟩,
      ∀ y ∈ planarCoset (K * q₀ * m) x₁, S'.φ w y =
        Int.fract (Φ.1 (fun i ↦ (αBar₁ w x₁ i : ℚ)) *
          (wedge w ((y - x₁).1 / ((K * q₀ * m : ℕ) : ℤ),
            (y - x₁).2 / ((K * q₀ * m : ℕ) : ℤ)) : ℝ) + Φ.1 (βBar₁ w x₁)) := by
    intro x₁ hx₁ w hw y hy
    have he := (Finset.mem_filter.mp hx₁).2
    have hp : (w, rep0 x₁) ∈ pairs₀ :=
      Finset.mem_biUnion.mpr ⟨⟨rep0 x₁, he⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hw⟩
    have hy0 : y ∈ planarCoset q₀ (rep0 x₁) := hrep0_const x₁ y hy ▸ (boxRep_spec hq₀_pos y).2
    rw [hfr₀_coset ⟨(w, rep0 x₁), hp⟩ y hy0,
      hmShift_coord x₁ w (hWₑ₀_sub ⟨rep0 x₁, he⟩ hw) y hy, hΦ_α₁ w x₁ hp, hΦ_β₁ w x₁ hp]
    congr 1; push_cast; ring
  have hsub_cos : ∀ {x₁ y : ℤ × ℤ},
      y ∈ planarCoset (K * q₀ * m) x₁ → y ∈ planarCoset q₀ (rep0 x₁) := fun {x₁ y} hy ↦ by
    rw [← hrep0_const x₁ y hy]; exact (boxRep_spec hq₀_pos y).2
  let hNF : NormalFormAt S' (K * q₀ * m) :=
    { combCosets := combC, equidCosets := equidC, zeroCosets := zeroC,
      disj_ce := hdisj_ce, disj_c0 := hdisj_c0, disj_e0 := hdisj_e0, union_eq := hunion_eq,
      comb_spec := fun x₁ hx₁ ↦ by
        have hc := (Finset.mem_filter.mp hx₁).2
        refine ⟨w₀_sub ⟨rep0 x₁, hc⟩, hw₀_mem _, fun y hy ↦ hw₀_01 ⟨rep0 x₁, hc⟩ y (hsub_cos hy),
          fun w hw hne y hy ↦ hw₀_other ⟨rep0 x₁, hc⟩ w hw hne y (hsub_cos hy),
          fun y hy ↦ hw₀_gT ⟨rep0 x₁, hc⟩ y (hsub_cos hy)⟩
      equid_spec := fun x₁ hx₁ ↦ by
        have he := (Finset.mem_filter.mp hx₁).2
        refine ⟨fun y hy ↦ (NF₀.equid_spec (rep0 x₁) he).1 y (hsub_cos hy),
          Wₑ₀ ⟨rep0 x₁, he⟩, hWₑ₀_sub _, hWₑ₀_card _,
          fun w hw hnot y hy ↦ hWₑ₀_other _ w hw hnot y (hsub_cos hy),
          fun w hw ↦ ?_⟩
        have hp : (w, rep0 x₁) ∈ pairs₀ :=
          Finset.mem_biUnion.mpr
            ⟨⟨rep0 x₁, he⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hw⟩
        refine ⟨Φ.1 (fun i ↦ (αBar₁ w x₁ i : ℚ)), Φ.1 (βBar₁ w x₁), ?_, ?_,
          hequid_fr x₁ hx₁ w hw⟩
        · rw [hΦ_α₁ w x₁ hp, hΦ_β₁ w x₁ hp]
          exact linearIndependent_scale_shift_real hk_pos (mShift w x₁) (hli₀ ⟨(w, rep0 x₁), hp⟩)
        · intro n₁ m₁
          have hpt : x₁ + n₁ • (((K * q₀ * m : ℕ) : ℤ) • w) +
              m₁ • (((K * q₀ * m : ℕ) : ℤ) • dualVec w) ∈ planarCoset (K * q₀ * m) x₁ :=
            mem_planarCoset_iff.mpr ⟨n₁ • w + m₁ • dualVec w, by ext <;> simp <;> ring⟩
          rw [hequid_fr x₁ hx₁ w hw _ hpt]
          have hq_ne : ((K * q₀ * m : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
          have hdiff : x₁ + n₁ • (((K * q₀ * m : ℕ) : ℤ) • w) +
              m₁ • (((K * q₀ * m : ℕ) : ℤ) • dualVec w) - x₁ =
              ((K * q₀ * m : ℕ) : ℤ) • (n₁ • w + m₁ • dualVec w) := by ext <;> simp <;> ring
          rw [hdiff]
          have hd : ((((K * q₀ * m : ℕ) : ℤ) • (n₁ • w + m₁ • dualVec w)).1 /
              ((K * q₀ * m : ℕ) : ℤ),
              (((K * q₀ * m : ℕ) : ℤ) • (n₁ • w + m₁ • dualVec w)).2 /
              ((K * q₀ * m : ℕ) : ℤ)) = n₁ • w + m₁ • dualVec w := by
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              exact Int.mul_ediv_cancel_left _ hq_ne
          rw [hd, wedge_add_right, wedge_zsmul_right, wedge_zsmul_right, wedge_self,
            wedge_dualVec ((isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w (hWₑ₀_sub _ hw))]
          simp
      zero_spec := fun x₁ hx₁ ↦ by
        have h0 := (Finset.mem_filter.mp hx₁).2
        refine ⟨fun w hw y hy ↦ (NF₀.zero_spec (rep0 x₁) h0).1 w hw y (hsub_cos hy), ?_⟩
        rcases (NF₀.zero_spec (rep0 x₁) h0).2 with hz | ho
        · exact Or.inl fun y hy ↦ hz y (hsub_cos hy)
        · exact Or.inr fun y hy ↦ ho y (hsub_cos hy) }
  have hmem_c : ∀ {x₁ : ℤ × ℤ}, x₁ ∈ hNF.combCosets → rep0 x₁ ∈ NF₀.combCosets :=
    fun {x₁} hx₁ ↦ (Finset.mem_filter.mp (show x₁ ∈ combC from hx₁)).2
  have hmem_e : ∀ {x₁ : ℤ × ℤ}, x₁ ∈ hNF.equidCosets → rep0 x₁ ∈ NF₀.equidCosets :=
    fun {x₁} hx₁ ↦ (Finset.mem_filter.mp (show x₁ ∈ equidC from hx₁)).2
  have hstep_per (y h : ℤ × ℤ) :
      y + ((K * q₀ * m : ℕ) : ℤ) • h = y + (q₀ : ℤ) • ((k : ℤ) • h) := by
    rw [hq_eq]; push_cast; ext <;> simp <;> ring
  refine ⟨{
    hq := hq, nf := hNF, gTilde_int := hgT_012,
    gTilde_periodic := fun y h ↦ by rw [hstep_per]; exact hgT₀_per y ((k : ℤ) • h)
    φ_periodic := fun w hw ↦ by
      have hp : IsDirPeriodic ((q₀ : ℤ) • w) (S'.φ w : ℤ × ℤ → ℝ) := by
        simpa [Nat.cast_smul_eq_nsmul] using hφ₀_per w hw
      have hkz := hp.zsmul (k : ℤ)
      rwa [show (k : ℤ) • ((q₀ : ℤ) • w) = (K * q₀ * m) • w by
        rw [hq_eq]; ext <;> simp <;> ring] at hkz
    combDir := fun x₁ ↦ if hc : rep0 x₁ ∈ NF₀.combCosets then w₀_sub ⟨rep0 x₁, hc⟩ else 0
    combDir_mem := fun x₁ hx₁ ↦ by
      have hc := hmem_c hx₁; simp only [hc, ↓reduceDIte, hw₀_mem]
    combDir_01 := fun x₁ hx₁ y hy ↦ by
      have hc := hmem_c hx₁; simp only [hc, ↓reduceDIte]
      exact hw₀_01 ⟨rep0 x₁, hc⟩ y (hsub_cos hy)
    combDir_other_zero := fun x₁ hx₁ w hw hne y hy ↦ by
      have hc := hmem_c hx₁; simp only [hc, ↓reduceDIte] at hne
      exact hw₀_other ⟨rep0 x₁, hc⟩ w hw hne y (hsub_cos hy)
    combDir_gTilde := fun x₁ hx₁ y hy ↦ hw₀_gT ⟨rep0 x₁, hmem_c hx₁⟩ y (hsub_cos hy)
    equidDirs := fun x₁ ↦ if he : rep0 x₁ ∈ NF₀.equidCosets then Wₑ₀ ⟨rep0 x₁, he⟩ else ∅
    equidDirs_sub := fun x₁ hx₁ ↦ by
      have he := hmem_e hx₁; simp only [he, ↓reduceDIte, hWₑ₀_sub]
    equidDirs_card := fun x₁ hx₁ ↦ by
      have he := hmem_e hx₁; simp only [he, ↓reduceDIte, hWₑ₀_card]
    equidDirs_other_zero := fun x₁ hx₁ w hw hnot y hy ↦ by
      have he := hmem_e hx₁; simp only [he, ↓reduceDIte] at hnot
      exact hWₑ₀_other _ w hw hnot y (hsub_cos hy)
    equidDirs_gTilde := fun x₁ hx₁ y hy ↦
      (NF₀.equid_spec (rep0 x₁) (hmem_e hx₁)).1 y (hsub_cos hy)
    d := d, Φ := Φ, Φ_injective := hΦ_inj, αBar := αBar₁, βBar := βBar₁,
    equid_linIndep := fun x₁ hx₁ w hw ↦ by
      have he := hmem_e hx₁; simp only [he, ↓reduceDIte] at hw
      have hp : (w, rep0 x₁) ∈ pairs₀ :=
        Finset.mem_biUnion.mpr ⟨⟨rep0 x₁, he⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hw⟩
      have hli_R : LinearIndependent ℚ
          (Φ.1 ∘ ![fun i ↦ (αBar₁ w x₁ i : ℚ), βBar₁ w x₁, Pi.single 0 1]) := by
        have hcomp : Φ.1 ∘ ![fun i ↦ (αBar₁ w x₁ i : ℚ), βBar₁ w x₁, Pi.single 0 1] =
            ![(k : ℝ) * α₀ ⟨(w, rep0 x₁), hp⟩,
              α₀ ⟨(w, rep0 x₁), hp⟩ * (mShift w x₁ : ℝ) + β₀ ⟨(w, rep0 x₁), hp⟩, (1 : ℝ)] := by
          ext j; fin_cases j
          · exact hΦ_α₁ w x₁ hp
          · exact hΦ_β₁ w x₁ hp
          · exact Φ.2
        rw [hcomp]
        exact linearIndependent_scale_shift_real hk_pos (mShift w x₁) (hli₀ ⟨(w, rep0 x₁), hp⟩)
      exact LinearIndependent.of_comp Φ.1 hli_R
    equid_φ_eq := fun x₁ hx₁ w hw y hy ↦ by
      have he := hmem_e hx₁; simp only [he, ↓reduceDIte] at hw
      exact hequid_fr x₁ (show x₁ ∈ equidC from hx₁) w hw y hy
    gBar := gBar,
    gBar_periodic := fun w hw x y h ↦ by rw [hstep_per]; exact hgBar_per₀ w hw x y ((k : ℤ) • h)
    gBar_coset := hgBar_coset, gBar_eq := hgBar_eq, gBar_sum := hgBar_sum }⟩

/-! ### 3. Section 9.2: Rationalization Ansatz -/

/-- Non-degeneracy of $\Phi^{\mathbb{Q}} \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{Q})$
(`ptc_variants.tex:1095`): for every $x_0 \in \Sigma_{\mathrm{e}}$ and $w \in W_{x_0,\mathrm{e}}$,
$\Phi^{\mathbb{Q}}(\overline{\beta}_{w,x_0})$ is not an integer linear combination of
$\Phi^{\mathbb{Q}}(\overline{\alpha}_{w,x_0})$ and $1$. -/
def IsNonDegenerate {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (D : IrrationalityData S' q) (ΦQ : Hom1 D.d ℚ) : Prop :=
  ∀ x₀ ∈ D.nf.equidCosets, ∀ w ∈ D.equidDirs x₀, ∀ m n : ℤ,
    ΦQ.1 (D.βBar w x₀) ≠ (m : ℚ) * ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) + (n : ℚ)

lemma isNonDegenerate_iff {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} {D : IrrationalityData S' q}
    {ΦQ : Hom1 D.d ℚ} : IsNonDegenerate D ΦQ ↔ ∀ x₀ ∈ D.nf.equidCosets, ∀ w ∈ D.equidDirs x₀,
      ∀ m n : ℤ, ΦQ.1 (D.βBar w x₀) ≠ (m : ℚ) * ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) + (n : ℚ) :=
  Iff.rfl

/-- Equidistributed indicator constraint (`\label{equi-con}`, `ptc_variants.tex:1111`): for every
$x_0 \in \Sigma_{\mathrm{e}}$ and $y \in \mathbb{Z}^2$, the sum of the three fractional parts lies
in $\{1, 2\}$. -/
def EquidIndicatorCond {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (D : IrrationalityData S' q) (Φ' : Hom1 D.d ℝ) : Prop :=
  ∀ x₀ ∈ D.nf.equidCosets, ∀ y : ℤ × ℤ,
    (∑ w ∈ D.equidDirs x₀,
      Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) + Φ'.1 (D.βBar w x₀))) = 1 ∨
    (∑ w ∈ D.equidDirs x₀,
      Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) + Φ'.1 (D.βBar w x₀))) = 2

lemma equidIndicatorCond_iff {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} {D : IrrationalityData S' q}
    {Φ' : Hom1 D.d ℝ} : EquidIndicatorCond D Φ' ↔ ∀ x₀ ∈ D.nf.equidCosets, ∀ y : ℤ × ℤ,
      (∑ w ∈ D.equidDirs x₀, Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) *
        (wedge w y : ℝ) + Φ'.1 (D.βBar w x₀))) = 1 ∨
      (∑ w ∈ D.equidDirs x₀, Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) *
        (wedge w y : ℝ) + Φ'.1 (D.βBar w x₀))) = 2 :=
  Iff.rfl

/-- Comparison identity (`\label{equi-con-compare}`, `ptc_variants.tex:1116-1125`): the real map
$\Phi$ satisfies `EquidIndicatorCond`. -/
theorem equidIndicatorCond_Phi {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q) :
    EquidIndicatorCond D D.Φ := by
  intro x₀ hx₀ y
  have hmem : x₀ + (q : ℤ) • y ∈ planarCoset q x₀ := mem_planarCoset_iff.mpr ⟨y, rfl⟩
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr D.hq.ne'
  have hsum : ∑ w ∈ D.equidDirs x₀,
      Int.fract (D.Φ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w y : ℝ) + D.Φ.1 (D.βBar w x₀)) =
      ∑ w ∈ S'.W, S'.φ w (x₀ + (q : ℤ) • y) := by
    rw [← Finset.union_sdiff_of_subset (D.equidDirs_sub x₀ hx₀),
      Finset.sum_union disjoint_sdiff_self_right,
      Finset.sum_eq_zero (fun w hw ↦ D.equidDirs_other_zero x₀ hx₀ w (Finset.mem_sdiff.mp hw).1
        (Finset.mem_sdiff.mp hw).2 _ hmem), add_zero]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [D.equid_φ_eq x₀ hx₀ w hw _ hmem]
    have hdiff : x₀ + (q : ℤ) • y - x₀ = (q : ℤ) • y := by abel
    have hdiv : (((q : ℤ) • y).1 / (q : ℤ), ((q : ℤ) • y).2 / (q : ℤ)) = y := by
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        exact Int.mul_ediv_cancel_left _ hq_ne
    rw [hdiff, hdiv]
  rw [hsum]
  have hdecomp := congrArg (fun u : BoundedFun (ℤ × ℤ) ℝ ↦ u (x₀ + (q : ℤ) • y)) S'.indicator_decomp
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply,
    D.equidDirs_gTilde x₀ hx₀ _ hmem] at hdecomp
  rw [indicatorLp_apply] at hdecomp
  by_cases hA : x₀ + (q : ℤ) • y ∈ A'
  · rw [Set.indicator_of_mem hA] at hdecomp; left; linarith
  · rw [Set.indicator_of_notMem hA] at hdecomp; right; linarith

/-- Rationalization ansatz reduction (`\label{indicator-cond}`,
`ptc_variants.tex:1078-1093`): a rational map
$\Phi^{\mathbb{Q}} \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{Q})$ together with periodic
rational functions $\varphi_w^{\mathbb{Q}}$ satisfying the indicator and sliced tiling conditions
yields a periodic indicator solution $f * \mathbf{1}_{A''} = g$. -/
theorem exists_periodic_indicator_of_rat_ansatz
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (ΦQ : Hom1 D.d ℚ) (φQ : (ℤ × ℤ) → BoundedFun (ℤ × ℤ) ℚ)
    (hφQ_per : ∀ w ∈ S'.W, φQ w ∈ periodicSubgroup (ℤ × ℤ) ℚ)
    (hind : ∀ x : ℤ × ℤ,
      ((⌊S'.gTilde x⌋ : ℚ) - ∑ w ∈ S'.W, φQ w x) = 0 ∨
      ((⌊S'.gTilde x⌋ : ℚ) - ∑ w ∈ S'.W, φQ w x) = 1)
    (htog : ∀ w ∈ S'.W, ∀ r ∈ f.support.image (wedge w), ∀ y : ℤ × ℤ,
      ΦQ.1 (D.gBar w (r • dualVec w) y) =
        convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero) w (r • dualVec w))
          (φQ w) y) :
    ∃ A'' : Set (ℤ × ℤ),
      indicatorLp (ℤ × ℤ) ℤ A'' ∈ periodicSubgroup (ℤ × ℤ) ℤ ∧
      convLp f (indicatorLp (ℤ × ℤ) ℤ A'') = g := by
  let A'' : Set (ℤ × ℤ) := {x | (⌊S'.gTilde x⌋ : ℚ) - ∑ w ∈ S'.W, φQ w x = 1}
  have hA''_val : ∀ x : ℤ × ℤ,
      (indicatorLp (ℤ × ℤ) ℤ A'' x : ℚ) = (⌊S'.gTilde x⌋ : ℚ) - ∑ w ∈ S'.W, φQ w x := by
    intro x; rw [indicatorLp_apply]
    rcases hind x with h0 | h1
    · have hnot : x ∉ A'' := fun h ↦ by
        change (⌊S'.gTilde x⌋ : ℚ) - ∑ w ∈ S'.W, φQ w x = 1 at h; linarith
      rw [Set.indicator_of_notMem hnot, Int.cast_zero, h0]
    · rw [Set.indicator_of_mem h1, Int.cast_one, h1]
  -- Periodicity of indicatorLp A''
  have hA''_per : indicatorLp (ℤ × ℤ) ℤ A'' ∈ periodicSubgroup (ℤ × ℤ) ℤ := by
    have hq_ev : EventuallyDivisible fun M ↦
        (∀ x h : ℤ × ℤ, S'.gTilde (x + (M : ℤ) • h) = S'.gTilde x) ∧
        (∀ w ∈ S'.W, ∀ x h : ℤ × ℤ, φQ w (x + (M : ℤ) • h) = φQ w x) := by
      refine EventuallyDivisible.and ?_ (EventuallyDivisible.forall_finset S'.W fun w hw ↦ ?_)
      · exact eventuallyDivisible_iff.mpr ⟨q, D.hq, fun M _ hdvd x h ↦ by
          obtain ⟨k, rfl⟩ := hdvd
          simpa [Nat.cast_mul, mul_smul] using D.gTilde_periodic x ((k : ℤ) • h)⟩
      · have hev := isLatticePeriodicFun_iff_eventuallyDivisible_nsmul.mp
          (mem_periodicSubgroup_iff.mp (hφQ_per w hw))
        exact hev.mono fun M _ hMp x z ↦ by simpa [Nat.cast_smul_eq_nsmul] using hMp x z
    obtain ⟨M, hM_pos, hM_spec⟩ := eventuallyDivisible_iff.mp hq_ev
    obtain ⟨hMg, hMφ⟩ := hM_spec M hM_pos dvd_rfl
    rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff_eventuallyDivisible_nsmul]
    refine eventuallyDivisible_iff.mpr ⟨M, hM_pos, fun N _ hdvd x h ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hdvd
    apply Int.cast_injective (α := ℚ)
    rw [hA''_val, hA''_val]
    have hg1 : S'.gTilde (x + (M * k) • h) = S'.gTilde x := by
      simpa [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using hMg x ((k : ℤ) • h)
    rw [hg1]; congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simpa [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using hMφ w hw x ((k : ℤ) • h)
  -- Convolution equation f * 1_{A''} = g
  refine ⟨A'', hA''_per, ?_⟩
  ext y
  apply Int.cast_injective (α := ℚ)
  rw [convLp_apply]; push_cast
  simp_rw [hA''_val, mul_sub, Finset.sum_sub_distrib]
  have hge0 := congrArg ΦQ.1 (D.gBar_sum y)
  rw [map_sub, map_smul, map_smul, ΦQ.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    map_sum] at hge0
  rw [hge0]; congr 1
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  let fQ : (ℤ × ℤ) →₀ ℚ := f.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [map_sum]
  have h1 : ∑ r ∈ f.support.image (wedge w), ΦQ.1 (D.gBar w (r • dualVec w) y) =
      ∑ r ∈ f.support.image (wedge w), convLp (cosetSlice fQ w (r • dualVec w)) (φQ w) y :=
    Finset.sum_congr rfl fun r hr ↦ htog w hw r hr y
  rw [h1]
  have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
  have hfQ_sup : fQ.support = f.support := by ext z; simp [fQ]
  have hfQ_sum : ∑ r ∈ f.support.image (wedge w), cosetSlice fQ w (r • dualVec w) = fQ := by
    simpa only [hfQ_sup] using sum_cosetSlice_wedge_eq fQ hw_prim
  have hconv_lin : ∀ s : Finset ℤ,
      ∑ r ∈ s, convLp (cosetSlice fQ w (r • dualVec w)) (φQ w) y =
        convLp (∑ r ∈ s, cosetSlice fQ w (r • dualVec w)) (φQ w) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [convLp_zero_left]
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr, Finset.sum_insert hr, convLp_add_left, lp.coeFn_add,
        Pi.add_apply, ih]
  rw [hconv_lin, hfQ_sum, convLp_apply, hfQ_sup]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [fQ]

/-! ### 4. Section 9.3: Eliminating the Combinatorial Data -/

/-- Integer shift $k_{w,b,x_0} = (b - w \wedge x_0) / q$ (`\label{vwinZ}`,
`ptc_variants.tex:1142`). -/
def kShift {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (_D : IrrationalityData S' q) (w : ℤ × ℤ) (b : ℤ) (x₀ : ℤ × ℤ) : ℤ :=
  (b - wedge w x₀) / (q : ℤ)

private lemma wedge_div_eq_m_add_kShift {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ}
    {A' : Set (ℤ × ℤ)} {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (D : IrrationalityData S' q) {w x₀ : ℤ × ℤ} (hw : IsPrimitivePlanar w)
    {n m a b h : ℤ} (hcos : (a - h) • w + b • dualVec w ∈ planarCoset q x₀) :
    let y : ℤ × ℤ := (n * (q : ℤ) + a) • w + (m * (q : ℤ) + b) • dualVec w
    y - h • w ∈ planarCoset q x₀ ∧
      wedge w ((y - h • w - x₀).1 / (q : ℤ), (y - h • w - x₀).2 / (q : ℤ)) =
        m + kShift D w b x₀ := by
  dsimp only
  obtain ⟨t, ht⟩ := mem_planarCoset_iff.mp hcos
  have hpt : (n * (q : ℤ) + a) • w + (m * (q : ℤ) + b) • dualVec w - h • w =
      x₀ + (q : ℤ) • (t + n • w + m • dualVec w) := by
    have : (n * (q : ℤ) + a) • w + (m * (q : ℤ) + b) • dualVec w - h • w =
        ((a - h) • w + b • dualVec w) + (q : ℤ) • (n • w + m • dualVec w) := by
      ext <;> simp <;> ring
    rw [this, ht]; ext <;> simp <;> ring
  refine ⟨mem_planarCoset_iff.mpr ⟨t + n • w + m • dualVec w, hpt⟩, ?_⟩
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr D.hq.ne'
  have hsub : (n * (q : ℤ) + a) • w + (m * (q : ℤ) + b) • dualVec w - h • w - x₀ =
      (q : ℤ) • (t + n • w + m • dualVec w) := by rw [hpt]; abel
  have hdiv : (((q : ℤ) • (t + n • w + m • dualVec w)).1 / (q : ℤ),
      ((q : ℤ) • (t + n • w + m • dualVec w)).2 / (q : ℤ)) = t + n • w + m • dualVec w := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      exact Int.mul_ediv_cancel_left _ hq_ne
  rw [hsub, hdiv, wedge_add_right, wedge_add_right, wedge_zsmul_right, wedge_zsmul_right,
    wedge_self, wedge_dualVec hw, mul_zero, add_zero, mul_one]
  have hwed := congrArg (wedge w) ht
  simp only [wedge_add_right, wedge_zsmul_right, wedge_self, wedge_dualVec hw, mul_zero, zero_add,
    mul_one] at hwed
  have hb_eq : b - wedge w x₀ = (q : ℤ) * wedge w t := by linarith
  simp only [kShift, hb_eq, Int.mul_ediv_cancel_left _ hq_ne]; ring

/-- Component $S_{w,b,a,x}(\tilde\Phi, m)$ (`\label{swb-def}`, `ptc_variants.tex:1150-1157`). -/
noncomputable def S_wbax {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (D : IrrationalityData S' q) (w : ℤ × ℤ) (b a : ℤ) (x : ℤ × ℤ)
    (Φ' : Hom1 D.d ℝ) (m : ℤ) : ℝ := by
  classical
  exact Φ'.1 (D.gBar w x (a • w + b • dualVec w + x)) -
    ∑ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
      ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
        (f (x + h • w) : ℝ) *
          Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * ((m + kShift D w b x₀ : ℤ) : ℝ) +
            Φ'.1 (D.βBar w x₀))

lemma S_wbax_eq {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b a : ℤ) (x : ℤ × ℤ) (Φ' : Hom1 D.d ℝ) (m : ℤ) :
    let _ := Classical.propDecidable
    S_wbax D w b a x Φ' m = Φ'.1 (D.gBar w x (a • w + b • dualVec w + x)) -
      ∑ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (x + h • w) : ℝ) * Int.fract (Φ'.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) *
            ((m + kShift D w b x₀ : ℤ) : ℝ) + Φ'.1 (D.βBar w x₀)) := by
  classical simp only [S_wbax]; convert rfl

/-- Tuple $S_{w,b}(\tilde\Phi, m) \in \mathbb{R}^{[q] \times F}$ (`ptc_variants.tex:1163`). -/
noncomputable def S_wb {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (Φ' : Hom1 D.d ℝ) (m : ℤ) : (stdBox q ×ˢ f.support) → ℝ :=
  fun p ↦ S_wbax D w b p.1.1 p.1.2 Φ' m

@[simp] lemma S_wb_apply {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (Φ' : Hom1 D.d ℝ) (m : ℤ) (p : stdBox q ×ˢ f.support) :
    S_wb D w b Φ' m p = S_wbax D w b p.1.1 p.1.2 Φ' m := by
  rw [S_wb]

/-- Finite space of tuples $(B_{x_0})_{x_0 \in \Sigma_{\mathrm{c}}}$ of $q$-periodic subsets of
$\mathbb{Z}$, represented as functions `Fin q → Bool`. -/
abbrev CombConfig {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q) : Type :=
  D.nf.combCosets → (Fin q → Bool)

/-- Combinatorial evaluation map $T_{w,b}((B_{x_0})_{x_0 \in \Sigma_{\mathrm{c}}}) \in
\mathbb{Z}^{[q] \times F}$ (`ptc_variants.tex:1167`, with the corrected condition
$(a - h) w + b w^* \in x_0 + q\mathbb{Z}^2$ matching `ptc_variants.tex:1147`). -/
noncomputable def T_wb {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) (B : CombConfig D) : (stdBox q ×ˢ f.support) → ℤ := by
  classical
  exact fun p ↦
    ∑ x₀ ∈ D.nf.combCosets.attach.filter (fun x₀ ↦ D.combDir x₀.1 = w),
      ∑ h ∈ (hSupport f w p.1.2).filter
          (fun h ↦ (p.1.1 - h) • w + b • dualVec w ∈ planarCoset q x₀.1),
        if B x₀ (intModFin D.hq (p.1.1 - h)) then f (p.1.2 + h • w) else 0

/-- Finite image $\Omega_{w,b} = \mathrm{im}(T_{w,b}) \subset \mathbb{Z}^{[q] \times F}$
(`ptc_variants.tex:1169`). -/
noncomputable def Ω_wb {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (w : ℤ × ℤ) (b : ℤ) : Finset ((stdBox q ×ˢ f.support) → ℤ) := by
  classical exact Finset.univ.image (T_wb D w b)

/-- Eliminated sliced tiling constraint (`\label{sliced-eq'}`, `ptc_variants.tex:1171`):
$S_{w,b}(\tilde\Phi, m) \in \Omega_{w,b}$ for all $w \in W$, $b \in [q]$, and $m \in \mathbb{Z}$. -/
def SlicedMemOmega {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ}
    (D : IrrationalityData S' q) (Φ' : Hom1 D.d ℝ) : Prop :=
  ∀ w ∈ S'.W, ∀ b ∈ stdBox q, ∀ m : ℤ,
    ∃ t ∈ Ω_wb D w b, ∀ p : stdBox q ×ˢ f.support, S_wb D w b Φ' m p = (t p : ℝ)

lemma slicedMemOmega_iff {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} {D : IrrationalityData S' q}
    {Φ' : Hom1 D.d ℝ} : SlicedMemOmega D Φ' ↔ ∀ w ∈ S'.W, ∀ b ∈ stdBox q, ∀ m : ℤ,
      ∃ t ∈ Ω_wb D w b, ∀ p : stdBox q ×ˢ f.support, S_wb D w b Φ' m p = (t p : ℝ) :=
  Iff.rfl

private lemma sum_by_cosets {q : ℕ} (hq : 0 < q) (I : Finset ℤ) (pt : ℤ → ℤ × ℤ)
    (F : ℤ → ℝ) :
    let _ := Classical.propDecidable
    ∑ h ∈ I, F h = ∑ x₀ ∈ boxFundDom q, ∑ h ∈ I.filter (fun h ↦ pt h ∈ planarCoset q x₀), F h := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun h ↦ fundDomProj (isFundamentalDomain_boxFundDom ⟨q, hq⟩) (pt h))
    (fun h _ ↦ (boxRep_spec hq (pt h)).1)]
  refine Finset.sum_congr rfl fun x₀ hx₀ ↦ Finset.sum_congr (by
    ext h; simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦
      ⟨fun hrep ↦ hrep ▸ (boxRep_spec hq (pt h)).2, fun hcos ↦ boxRep_eq hq hx₀ hcos⟩)
    fun _ _ ↦ rfl

/-- Comparison identity (`\label{swb-orig}`, `ptc_variants.tex:1182`): the real map $\Phi$
satisfies `SlicedMemOmega`. -/
theorem slicedMemOmega_Phi {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q) :
    SlicedMemOmega D D.Φ := by
  classical
  intro w hw b _hb m
  have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
  -- Construct witnessing q-periodic combinatorial sets from S'.φ
  let B : CombConfig D := fun x₀ i ↦
    decide (S'.φ (D.combDir x₀.1) ((i.1 : ℤ) • w + (m * (q : ℤ) + b) • dualVec w) = 1)
  refine ⟨T_wb D w b B, Finset.mem_image_of_mem _ (Finset.mem_univ B), fun p ↦ ?_⟩
  rcases p with ⟨⟨a, x⟩, hp⟩
  dsimp only [S_wb, S_wbax, T_wb]
  let y : ℤ × ℤ := a • w + (m * (q : ℤ) + b) • dualVec w
  have hg_per : D.gBar w x (a • w + b • dualVec w + x) = D.gBar w x (y + x) := by
    have heq : y + x = (a • w + b • dualVec w + x) + (q : ℤ) • (m • dualVec w) := by
      ext <;> simp [y] <;> ring
    rw [heq, D.gBar_periodic w hw]
  rw [hg_per, D.gBar_eq w hw x (y + x), convLp_cosetSlice_eq_sum_hSupport f hw_prim (S'.φ w)]
  -- Partition the sum over h ∈ hSupport f w x by cosets x₀ ∈ boxFundDom q
  rw [sum_by_cosets D.hq (hSupport f w x) (fun h ↦ (a - h) • w + b • dualVec w),
    ← D.nf.union_eq,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨D.nf.disj_c0, D.nf.disj_e0⟩),
    Finset.sum_union D.nf.disj_ce]
  -- Zero cosets vanish
  have hzero_sum : ∑ x₀ ∈ D.nf.zeroCosets,
      ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
        (f (x + h • w) : ℝ) * S'.φ w (y - h • w) = 0 := by
    refine Finset.sum_eq_zero fun x₀ hx₀ ↦ Finset.sum_eq_zero fun h hh ↦ ?_
    have hcos := (Finset.mem_filter.mp hh).2
    have hycos : y - h • w ∈ planarCoset q x₀ := by
      have := (wedge_div_eq_m_add_kShift D hw_prim (n := 0) (m := m) hcos).1
      simpa [y] using this
    rw [(D.nf.zero_spec x₀ hx₀).1 w hw _ hycos, mul_zero]
  -- Equidistributed cosets match the subtracted term in S_wbax
  have hequid_sum : ∑ x₀ ∈ D.nf.equidCosets,
      ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
        (f (x + h • w) : ℝ) * S'.φ w (y - h • w) =
      ∑ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (x + h • w) : ℝ) *
            Int.fract (D.Φ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * ((m + kShift D w b x₀ : ℤ) : ℝ) +
              D.Φ.1 (D.βBar w x₀)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
    split_ifs with hwe
    · refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hcos := (Finset.mem_filter.mp hh).2
      have hwk := wedge_div_eq_m_add_kShift D hw_prim (n := 0) (m := m) hcos
      simp only [zero_mul, zero_add] at hwk
      rw [D.equid_φ_eq x₀ hx₀ w hwe (y - h • w) hwk.1, hwk.2]
    · refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hcos := (Finset.mem_filter.mp hh).2
      have hycos : y - h • w ∈ planarCoset q x₀ := by
        simpa [y] using (wedge_div_eq_m_add_kShift D hw_prim (n := 0) (m := m) hcos).1
      rw [D.equidDirs_other_zero x₀ hx₀ w hw hwe _ hycos, mul_zero]
  -- Combinatorial cosets match T_wb D w b B
  have hcomb_sum : ∑ x₀ ∈ D.nf.combCosets,
      ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
        (f (x + h • w) : ℝ) * S'.φ w (y - h • w) =
      ((∑ x₀ ∈ D.nf.combCosets.attach.filter (fun x₀ ↦ D.combDir x₀.1 = w),
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀.1),
          if B x₀ (intModFin D.hq (a - h)) then f (x + h • w) else 0 : ℤ) : ℝ) := by
    rw [← Finset.sum_attach D.nf.combCosets, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    split_ifs with hdir
    · rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hcos := (Finset.mem_filter.mp hh).2
      have hycos : y - h • w ∈ planarCoset q x₀.1 := by
        simpa [y] using (wedge_div_eq_m_add_kShift D hw_prim (n := 0) (m := m) hcos).1
      have hper_w : S'.φ w (y - h • w) =
          S'.φ w (((intModFin D.hq (a - h)).1 : ℤ) • w + (m * (q : ℤ) + b) • dualVec w) := by
        have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast D.hq
        have hrem : ((intModFin D.hq (a - h)).1 : ℤ) = (a - h) % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
        have hpt : y - h • w =
            (((intModFin D.hq (a - h)).1 : ℤ) • w + (m * (q : ℤ) + b) • dualVec w) +
              ((a - h) / (q : ℤ)) • (q • w) := by
          rw [hrem, ← Nat.cast_smul_eq_nsmul ℤ q w]
          have hdiv := Int.emod_add_mul_ediv (a - h) (q : ℤ)
          ext
          · simp only [y, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            linear_combination -hdiv * w.1
          · simp only [y, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            linear_combination -hdiv * w.2
        rw [hpt]
        exact (isDirPeriodic_iff.mp ((D.φ_periodic w hw).zsmul ((a - h) / (q : ℤ)))) _
      rw [hper_w]
      have h01 := D.combDir_01 x₀.1 x₀.2 (y - h • w) hycos
      rw [hdir, hper_w] at h01
      simp only [B, hdir, decide_eq_true_eq]
      rcases h01 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    · refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hycos : y - h • w ∈ planarCoset q x₀.1 := by
        simpa [y] using (wedge_div_eq_m_add_kShift D hw_prim (n := 0) (m := m)
          (Finset.mem_filter.mp hh).2).1
      rw [D.combDir_other_zero x₀.1 x₀.2 w hw (Ne.symm hdir) _ hycos, mul_zero]
  rw [hzero_sum, add_zero, hequid_sum, hcomb_sum, add_sub_cancel_right]

/-- Main reduction of Sections 9.2–9.3 (`ptc_variants.tex:1173-1190`): any rational map
$\Phi^{\mathbb{Q}} \in \mathrm{Hom}_1(\mathbb{Q}^{d+1}, \mathbb{Q})$ obeying the equidistributed
indicator constraint `(a)` and the combinatorial membership constraint `(b)` yields a periodic
indicator solution $f * \mathbf{1}_{A''} = g$. -/
theorem exists_periodic_indicator_of_rat_hom1
    {f : (ℤ × ℤ) →₀ ℤ} {g : BoundedFun (ℤ × ℤ) ℤ} {A' : Set (ℤ × ℤ)}
    {S' : IndicatorStructuredSolution f g A'} {q : ℕ} (D : IrrationalityData S' q)
    (ΦQ : Hom1 D.d ℚ) (hequi : EquidIndicatorCond D (hom1RatToReal ΦQ))
    (hslice : SlicedMemOmega D (hom1RatToReal ΦQ)) :
    ∃ A'' : Set (ℤ × ℤ), indicatorLp (ℤ × ℤ) ℤ A'' ∈ periodicSubgroup (ℤ × ℤ) ℤ ∧
      convLp f (indicatorLp (ℤ × ℤ) ℤ A'') = g := by
  classical
  let M : ℕ := ∏ x₀ ∈ D.nf.equidCosets, ∏ w ∈ D.equidDirs x₀,
    (ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ))).den
  have hM_pos : 0 < M := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have hM_int : ∀ x₀ ∈ D.nf.equidCosets, ∀ w ∈ D.equidDirs x₀,
      ∃ z : ℤ, (M : ℚ) * ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) = (z : ℚ) := by
    intro x₀ hx₀ w hw
    set r := ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ))
    obtain ⟨t, ht⟩ : r.den ∣ M :=
      dvd_trans (Finset.dvd_prod_of_mem (fun w' ↦ (ΦQ.1 (fun i ↦ (D.αBar w' x₀ i : ℚ))).den) hw)
        (Finset.dvd_prod_of_mem
          (fun x' ↦ ∏ w' ∈ D.equidDirs x', (ΦQ.1 (fun i ↦ (D.αBar w' x' i : ℚ))).den) hx₀)
    refine ⟨(t : ℤ) * r.num, ?_⟩
    rw [ht, Nat.cast_mul, mul_comm (r.den : ℚ) (t : ℚ), mul_assoc, mul_comm (r.den : ℚ) r,
      Rat.mul_den_eq_num r]; push_cast; ring
  have hSwb_per (w : ℤ × ℤ) (b : ℤ) :
      IsRelPeriodic (AddSubgroup.zmultiples (M : ℤ))
        (fun m : ℤ ↦ S_wb D w b (hom1RatToReal ΦQ) m) := by
    rw [isRelPeriodic_iff]; intro m γ hγ
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hγ
    ext p; simp only [S_wb, S_wbax, hom1RatToReal_apply]; congr 1
    refine Finset.sum_congr rfl fun x₀ hx₀ ↦ Finset.sum_congr rfl fun h _ ↦ ?_; congr 1
    obtain ⟨hx₀e, hwe⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨z, hz⟩ := hM_int x₀ hx₀e w hwe
    have hadd : (ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) : ℝ) *
        ((m + t • (M : ℤ) + kShift D w b x₀ : ℤ) : ℝ) + (ΦQ.1 (D.βBar w x₀) : ℝ) =
        ((ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) : ℝ) * ((m + kShift D w b x₀ : ℤ) : ℝ) +
          (ΦQ.1 (D.βBar w x₀) : ℝ)) + ((t * z : ℤ) : ℝ) := by
      have hzR : (M : ℝ) * (ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) : ℝ) = (z : ℝ) := by
        exact_mod_cast hz
      simp only [zsmul_eq_mul]; push_cast; linear_combination (t : ℝ) * hzR
    rw [hadd, Int.fract_add_intCast]
  have hB_per_ex : ∀ wb : S'.W ×ˢ stdBox q, ∃ B_per : ℤ → CombConfig D,
      IsRelPeriodic (AddSubgroup.zmultiples (M : ℤ)) B_per ∧
      ∀ m : ℤ, ∀ p : stdBox q ×ˢ f.support,
        (T_wb D wb.1.1 wb.1.2 (B_per m) p : ℝ) = S_wb D wb.1.1 wb.1.2 (hom1RatToReal ΦQ) m p := by
    rintro ⟨⟨w, b⟩, hwb⟩
    obtain ⟨hw, hb⟩ := Finset.mem_product.mp hwb
    have hex_m : ∀ m : ℤ, ∃ B : CombConfig D,
        (fun p ↦ (T_wb D w b B p : ℝ)) = S_wb D w b (hom1RatToReal ΦQ) m := fun m ↦ by
      obtain ⟨t, htΩ, hteq⟩ := hslice w hw b hb m
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp htΩ
      exact ⟨B, funext fun p ↦ (hteq p).symm⟩
    choose B_raw hB_raw using hex_m
    obtain ⟨B_per, hper, hcomp⟩ := exists_periodic_comp_eq (AddSubgroup.zmultiples (M : ℤ))
      (hSwb_per w b) (fun B : CombConfig D ↦ fun p ↦ (T_wb D w b B p : ℝ)) (funext hB_raw)
    exact ⟨B_per, hper, fun m p ↦ congrFun (congrFun hcomp m) p⟩
  choose B_per hB_per_per hB_per_eq using hB_per_ex
  have hq' : (0 : ℤ) < (q : ℤ) := by exact_mod_cast D.hq
  let sRem (c : ℤ) : ℤ := fundDomProj (isFundamentalDomain_stdBox D.hq) c
  let sQuo (c : ℤ) : ℤ := (c - sRem c) / (q : ℤ)
  have hsRem_mem (c : ℤ) : sRem c ∈ stdBox q :=
    Finset.mem_coe.mp (fundDomProj_mem (isFundamentalDomain_stdBox D.hq) c)
  have hsRem_eq (c : ℤ) : sQuo c * (q : ℤ) + sRem c = c := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (sub_fundDomProj_mem (isFundamentalDomain_stdBox D.hq) c)
    have hck : c - sRem c = k * (q : ℤ) := hk.symm
    have hq_k : sQuo c = k := by dsimp [sQuo]; rw [hck, Int.mul_ediv_cancel _ hq'.ne']
    rw [hq_k]; linarith
  have hsRem_add (c t : ℤ) : sRem (c + t * (q : ℤ)) = sRem c :=
    (fundDomProj_eq_iff (isFundamentalDomain_stdBox D.hq)).mpr
      ⟨Finset.mem_coe.mpr (hsRem_mem c), AddSubgroup.mem_zmultiples_iff.mpr
        ⟨sQuo c + t, by
          change (sQuo c + t) * (q : ℤ) = c + t * (q : ℤ) - sRem c
          linarith [hsRem_eq c]⟩⟩
  have hsQuo_add (c t : ℤ) : sQuo (c + t * (q : ℤ)) = sQuo c + t := by
    have h1 := hsRem_eq (c + t * (q : ℤ)); rw [hsRem_add] at h1
    have h2 := hsRem_eq c
    exact mul_right_cancel₀ hq'.ne' (by linarith)
  have hsRem_of_mem {b : ℤ} (hb : b ∈ stdBox q) : sRem b = b :=
    (fundDomProj_eq_iff (isFundamentalDomain_stdBox D.hq)).mpr
      ⟨Finset.mem_coe.mpr hb, by simp⟩
  have hsQuo_of_mem {b : ℤ} (hb : b ∈ stdBox q) : sQuo b = 0 := by
    dsimp [sQuo]; rw [hsRem_of_mem hb, sub_self, Int.zero_ediv]
  let combBool (x₀ : D.nf.combCosets) (y : ℤ × ℤ) : Bool :=
    let w := D.combDir x₀.1
    let c := wedge w y
    B_per ⟨(w, sRem c), Finset.mem_product.mpr ⟨D.combDir_mem x₀.1 x₀.2, hsRem_mem c⟩⟩
      (sQuo c) x₀ (intModFin D.hq (-wedge (dualVec w) y))
  have hcombBool_per (x₀ : D.nf.combCosets) (y h : ℤ × ℤ) :
      combBool x₀ (y + ((M * q : ℕ) : ℤ) • h) = combBool x₀ y := by
    have hc : wedge (D.combDir x₀.1) (y + ((M * q : ℕ) : ℤ) • h) =
        wedge (D.combDir x₀.1) y + ((M : ℤ) * wedge (D.combDir x₀.1) h) * (q : ℤ) := by
      rw [wedge_add_right, wedge_zsmul_right]; push_cast; ring
    have hb : sRem (wedge (D.combDir x₀.1) (y + ((M * q : ℕ) : ℤ) • h)) =
        sRem (wedge (D.combDir x₀.1) y) := by rw [hc, hsRem_add]
    have hm : sQuo (wedge (D.combDir x₀.1) (y + ((M * q : ℕ) : ℤ) • h)) =
        sQuo (wedge (D.combDir x₀.1) y) + (wedge (D.combDir x₀.1) h) • (M : ℤ) := by
      rw [hc, hsQuo_add, zsmul_eq_mul, Int.cast_id]; ring
    have hn : -wedge (dualVec (D.combDir x₀.1)) (y + ((M * q : ℕ) : ℤ) • h) =
        -wedge (dualVec (D.combDir x₀.1)) y +
          (-((M : ℤ) * wedge (dualVec (D.combDir x₀.1)) h)) * (q : ℤ) := by
      rw [wedge_add_right, wedge_zsmul_right]; push_cast; ring
    dsimp only [combBool]; simp only [hb, hm, hn, intModFin_add_mul]
    have hper := (isRelPeriodic_iff.mp (hB_per_per ⟨(D.combDir x₀.1,
      sRem (wedge (D.combDir x₀.1) y)),
      Finset.mem_product.mpr ⟨D.combDir_mem x₀.1 x₀.2, hsRem_mem _⟩⟩))
      (sQuo (wedge (D.combDir x₀.1) y)) ((wedge (D.combDir x₀.1) h) • (M : ℤ))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨wedge (D.combDir x₀.1) h, rfl⟩)
    exact congrFun (congrFun hper x₀) (intModFin D.hq (-wedge (dualVec (D.combDir x₀.1)) y))
  let rep (y : ℤ × ℤ) : ℤ × ℤ := fundDomProj (isFundamentalDomain_boxFundDom ⟨q, D.hq⟩) y
  have hrep_per (y h : ℤ × ℤ) : rep (y + ((M * q : ℕ) : ℤ) • h) = rep y := by
    refine boxRep_eq D.hq (boxRep_spec D.hq y).1 ?_
    obtain ⟨t, ht⟩ := mem_planarCoset_iff.mp (boxRep_spec D.hq y).2
    refine mem_planarCoset_iff.mpr ⟨t + (M : ℤ) • h, ?_⟩
    have hy_sub : y - rep y = (q : ℤ) • t := sub_eq_of_eq_add' ht
    calc y + ((M * q : ℕ) : ℤ) • h = rep y + ((y - rep y) + ((M * q : ℕ) : ℤ) • h) := by abel
      _ = rep y + ((q : ℤ) • t + ((M * q : ℕ) : ℤ) • h) := by rw [hy_sub]
      _ = rep y + (q : ℤ) • (t + (M : ℤ) • h) := by push_cast; ext <;> simp <;> ring
  let φQ_fn (w y : ℤ × ℤ) : ℚ :=
    let x₀ := rep y
    if hc : x₀ ∈ D.nf.combCosets then
      if w = D.combDir x₀ then if combBool ⟨x₀, hc⟩ y then 1 else 0 else 0
    else if x₀ ∈ D.nf.equidCosets then
      if w ∈ D.equidDirs x₀ then
        Int.fract (ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) *
          (wedge w ((y - x₀).1 / (q : ℤ), (y - x₀).2 / (q : ℤ)) : ℚ) + ΦQ.1 (D.βBar w x₀))
      else 0
    else 0
  have hφQ_fn_per (w y h : ℤ × ℤ) : φQ_fn w (y + ((M * q : ℕ) : ℤ) • h) = φQ_fn w y := by
    dsimp only [φQ_fn]; rw [hrep_per y h]
    by_cases hc : rep y ∈ D.nf.combCosets
    · simp only [hc, ↓reduceDIte, hcombBool_per ⟨rep y, hc⟩ y h]
    · simp only [hc, ↓reduceDIte]
      by_cases he : rep y ∈ D.nf.equidCosets
      · simp only [he, ↓reduceIte]
        by_cases hwe : w ∈ D.equidDirs (rep y)
        · simp only [hwe, ↓reduceIte]
          obtain ⟨t, ht⟩ := mem_planarCoset_iff.mp (boxRep_spec D.hq y).2
          have h1 : y - rep y = (q : ℤ) • t := sub_eq_of_eq_add' ht
          have h2 : y + ((M * q : ℕ) : ℤ) • h - rep y = (q : ℤ) • (t + (M : ℤ) • h) := by
            calc y + ((M * q : ℕ) : ℤ) • h - rep y
                = (y - rep y) + ((M * q : ℕ) : ℤ) • h := by abel
              _ = (q : ℤ) • t + ((M * q : ℕ) : ℤ) • h := by rw [h1]
              _ = (q : ℤ) • (t + (M : ℤ) • h) := by push_cast; ext <;> simp <;> ring
          have hd1 : (((q : ℤ) • t).1 / (q : ℤ), ((q : ℤ) • t).2 / (q : ℤ)) = t := by
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              exact Int.mul_ediv_cancel_left _ hq'.ne'
          have hd2 : (((q : ℤ) • (t + (M : ℤ) • h)).1 / (q : ℤ),
              ((q : ℤ) • (t + (M : ℤ) • h)).2 / (q : ℤ)) = t + (M : ℤ) • h := by
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              exact Int.mul_ediv_cancel_left _ hq'.ne'
          rw [h1, h2, hd1, hd2, wedge_add_right, wedge_zsmul_right]
          obtain ⟨z, hz⟩ := hM_int (rep y) he w hwe
          have hadd : ΦQ.1 (fun i ↦ (D.αBar w (rep y) i : ℚ)) *
              ((wedge w t + (M : ℤ) * wedge w h : ℤ) : ℚ) + ΦQ.1 (D.βBar w (rep y)) =
              (ΦQ.1 (fun i ↦ (D.αBar w (rep y) i : ℚ)) * (wedge w t : ℚ) +
                ΦQ.1 (D.βBar w (rep y))) + ((wedge w h * z : ℤ) : ℚ) := by
            push_cast; linear_combination (wedge w h : ℚ) * hz
          rw [hadd, Int.fract_add_intCast]
        · simp only [hwe, ↓reduceIte]
      · simp only [he, ↓reduceIte]
  have hφQ_fn_bd (w y : ℤ × ℤ) : ‖φQ_fn w y‖ ≤ 1 := by
    dsimp only [φQ_fn]; split_ifs
    · norm_num
    · norm_num
    · norm_num
    · rw [← Rat.norm_cast_real, Real.norm_eq_abs, rat_cast_fract,
        abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · norm_num
    · norm_num
  let φQ (w : ℤ × ℤ) : BoundedFun (ℤ × ℤ) ℚ := mkBoundedFun (φQ_fn w) 1 (hφQ_fn_bd w)
  have hφQ_per : ∀ w ∈ S'.W, φQ w ∈ periodicSubgroup (ℤ × ℤ) ℚ := by
    intro w _
    rw [mem_periodicSubgroup_iff, isLatticePeriodicFun_iff_eventuallyDivisible_nsmul]
    refine eventuallyDivisible_iff.mpr ⟨M * q, Nat.mul_pos hM_pos D.hq, fun N _ hdvd y h ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hdvd; simp only [φQ, mkBoundedFun_apply]
    simpa [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul] using hφQ_fn_per w y ((k : ℤ) • h)
  have hind : ∀ y : ℤ × ℤ,
      ((⌊S'.gTilde y⌋ : ℚ) - ∑ w ∈ S'.W, φQ w y) = 0 ∨
      ((⌊S'.gTilde y⌋ : ℚ) - ∑ w ∈ S'.W, φQ w y) = 1 := by
    intro y; set x₀ := rep y; have hy_cos := (boxRep_spec D.hq y).2
    have hmem : x₀ ∈ D.nf.combCosets ∪ D.nf.equidCosets ∪ D.nf.zeroCosets :=
      D.nf.union_eq.symm ▸ (boxRep_spec D.hq y).1
    rcases Finset.mem_union.mp hmem with hce | hz
    · rcases Finset.mem_union.mp hce with hc | he
      · have hg1 : (⌊S'.gTilde y⌋ : ℚ) = 1 := by
          rw [D.combDir_gTilde x₀ hc y hy_cos]; norm_num
        have hsum : ∑ w ∈ S'.W, φQ w y = if combBool ⟨x₀, hc⟩ y then 1 else 0 := by
          rw [Finset.sum_eq_single (D.combDir x₀)]
          · simp [φQ, φQ_fn, x₀, hc]
          · intro w _ hne; simp [φQ, φQ_fn, x₀, hc, hne]
          · intro hnot; exact absurd (D.combDir_mem x₀ hc) hnot
        rw [hg1, hsum]; cases combBool ⟨x₀, hc⟩ y <;> simp
      · have hnotc : x₀ ∉ D.nf.combCosets := Finset.disjoint_right.mp D.nf.disj_ce he
        have hg2 : (⌊S'.gTilde y⌋ : ℚ) = 2 := by
          rw [D.equidDirs_gTilde x₀ he y hy_cos]; norm_num
        obtain ⟨t, ht⟩ := mem_planarCoset_iff.mp hy_cos
        have hdiv : ((y - x₀).1 / (q : ℤ), (y - x₀).2 / (q : ℤ)) = t := by
          rw [show y - x₀ = (q : ℤ) • t from sub_eq_of_eq_add' ht]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            exact Int.mul_ediv_cancel_left _ hq'.ne'
        have hsum_R : ((∑ w ∈ S'.W, φQ w y : ℚ) : ℝ) = 1 ∨
            ((∑ w ∈ S'.W, φQ w y : ℚ) : ℝ) = 2 := by
          have hsum_eq : ∑ w ∈ S'.W, φQ w y = ∑ w ∈ D.equidDirs x₀,
              Int.fract (ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) * (wedge w t : ℚ) +
                ΦQ.1 (D.βBar w x₀)) := by
            rw [← Finset.union_sdiff_of_subset (D.equidDirs_sub x₀ he),
              Finset.sum_union disjoint_sdiff_self_right]
            have hrest : ∑ w ∈ S'.W \ D.equidDirs x₀, φQ w y = 0 :=
              Finset.sum_eq_zero fun w hw ↦ by
                simp [φQ, φQ_fn, x₀, hnotc, he, (Finset.mem_sdiff.mp hw).2]
            rw [hrest, add_zero]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [show rep y = x₀ from rfl]
            simp only [hnotc, ↓reduceDIte, he, ↓reduceIte, hw, hdiv]
          rw [hsum_eq, Rat.cast_sum]
          simpa only [rat_cast_fract, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast,
            hom1RatToReal_apply] using hequi x₀ he t
        rw [hg2]
        rcases hsum_R with h1 | h2
        · right; have h1Q : ∑ w ∈ S'.W, φQ w y = 1 := by exact_mod_cast h1
          linarith
        · left; have h2Q : ∑ w ∈ S'.W, φQ w y = 2 := by exact_mod_cast h2
          linarith
    · have hnotc : x₀ ∉ D.nf.combCosets := Finset.disjoint_right.mp D.nf.disj_c0 hz
      have hnote : x₀ ∉ D.nf.equidCosets := Finset.disjoint_right.mp D.nf.disj_e0 hz
      have hsum : ∑ w ∈ S'.W, φQ w y = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by simp [φQ, φQ_fn, x₀, hnotc, hnote]
      rw [hsum, sub_zero]
      rcases (D.nf.zero_spec x₀ hz).2 with h0 | h1
      · left; rw [h0 y hy_cos]; norm_num
      · right; rw [h1 y hy_cos]; norm_num
  have htog : ∀ w ∈ S'.W, ∀ r ∈ f.support.image (wedge w), ∀ z : ℤ × ℤ,
      ΦQ.1 (D.gBar w (r • dualVec w) z) =
        convLp (cosetSlice (f.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero) w (r • dualVec w))
          (φQ w) z := by
    intro w hw r hr z; obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hr
    have hw_prim := (isPlanarIndepPrimitiveSet_iff.mp S'.W_indep).1 w hw
    have hweq : wedge w (wedge w x • dualVec w) = wedge w x := by
      rw [wedge_zsmul_right, wedge_dualVec hw_prim, mul_one]
    rw [D.gBar_coset w hw _ x hweq,
      cosetSlice_eq_of_wedge_eq (f.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero) hw_prim hweq]
    set y : ℤ × ℤ := z - x; rw [show z = y + x by dsimp [y]; abel]
    set c : ℤ := wedge w y; set n_full : ℤ := -wedge (dualVec w) y
    set b : ℤ := sRem c; set m : ℤ := sQuo c; set a : ℤ := sRem n_full; set n : ℤ := sQuo n_full
    have ha_box : a ∈ stdBox q := hsRem_mem n_full; have hb_box : b ∈ stdBox q := hsRem_mem c
    have hy_basis : y = (n * (q : ℤ) + a) • w + (m * (q : ℤ) + b) • dualVec w := by
      have hcr := planar_cramer hw_prim y
      rw [hsRem_eq n_full, hsRem_eq c]; dsimp [n_full, c]; nth_rw 1 [hcr]; rw [neg_smul]; abel
    apply Rat.cast_injective (α := ℝ)
    rw [convLp_cosetSlice_eq_sum_hSupport f hw_prim (φQ w), Rat.cast_sum]
    simp_rw [Rat.cast_mul, Rat.cast_intCast]
    have hBeq := hB_per_eq ⟨(w, b), Finset.mem_product.mpr ⟨hw, hb_box⟩⟩ m
      ⟨(a, x), Finset.mem_product.mpr ⟨ha_box, hxF⟩⟩
    dsimp only [S_wb, S_wbax, T_wb] at hBeq; simp only [hom1RatToReal_apply] at hBeq
    have hg_per : D.gBar w x (a • w + b • dualVec w + x) = D.gBar w x (y + x) := by
      have hpt : y + x = (a • w + b • dualVec w + x) + (q : ℤ) • (n • w + m • dualVec w) := by
        rw [hy_basis]; ext <;> simp <;> ring
      rw [hpt, D.gBar_periodic w hw]
    rw [hg_per] at hBeq
    rw [sum_by_cosets D.hq (hSupport f w x) (fun h ↦ (a - h) • w + b • dualVec w),
      ← D.nf.union_eq,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨D.nf.disj_c0, D.nf.disj_e0⟩),
      Finset.sum_union D.nf.disj_ce]
    have hz_sum : ∑ x₀ ∈ D.nf.zeroCosets,
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (x + h • w) : ℝ) * (φQ w (y - h • w) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x₀ hx₀ ↦ Finset.sum_eq_zero fun h hh ↦ ?_
      have hycos : y - h • w ∈ planarCoset q x₀ := by
        rw [hy_basis]; exact (wedge_div_eq_m_add_kShift D hw_prim (Finset.mem_filter.mp hh).2).1
      have hrx : rep (y - h • w) = x₀ := boxRep_eq D.hq
        (D.nf.union_eq ▸ Finset.mem_union_right _ hx₀) hycos
      have hnotc : x₀ ∉ D.nf.combCosets := Finset.disjoint_right.mp D.nf.disj_c0 hx₀
      have hnote : x₀ ∉ D.nf.equidCosets := Finset.disjoint_right.mp D.nf.disj_e0 hx₀
      rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [hrx]; simp [hnotc, hnote]
    have he_sum : ∑ x₀ ∈ D.nf.equidCosets,
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (x + h • w) : ℝ) * (φQ w (y - h • w) : ℝ) =
        ∑ x₀ ∈ D.nf.equidCosets.filter (fun x₀ ↦ w ∈ D.equidDirs x₀),
          ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
            (f (x + h • w) : ℝ) *
              Int.fract ((ΦQ.1 (fun i ↦ (D.αBar w x₀ i : ℚ)) : ℝ) *
                ((m + kShift D w b x₀ : ℤ) : ℝ) + (ΦQ.1 (D.βBar w x₀) : ℝ)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x₀ hx₀ ↦ ?_
      have hnotc : x₀ ∉ D.nf.combCosets := Finset.disjoint_right.mp D.nf.disj_ce hx₀
      split_ifs with hwe
      · refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hwk := wedge_div_eq_m_add_kShift D hw_prim (n := n) (m := m)
          (Finset.mem_filter.mp hh).2
        rw [← hy_basis] at hwk
        have hrx : rep (y - h • w) = x₀ := boxRep_eq D.hq
          (D.nf.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx₀)) hwk.1
        rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [hrx]
        simp only [hnotc, ↓reduceDIte, hx₀, ↓reduceIte, hwe, hwk.2, rat_cast_fract, Rat.cast_add,
          Rat.cast_mul, Rat.cast_intCast]
      · refine Finset.sum_eq_zero fun h hh ↦ ?_
        have hycos : y - h • w ∈ planarCoset q x₀ := by
          rw [hy_basis]; exact (wedge_div_eq_m_add_kShift D hw_prim (Finset.mem_filter.mp hh).2).1
        have hrx : rep (y - h • w) = x₀ := boxRep_eq D.hq
          (D.nf.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx₀)) hycos
        rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [hrx]; simp [hnotc, hx₀, hwe]
    have hc_sum : ∑ x₀ ∈ D.nf.combCosets,
        ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀),
          (f (x + h • w) : ℝ) * (φQ w (y - h • w) : ℝ) =
        ((∑ x₀ ∈ D.nf.combCosets.attach.filter (fun x₀ ↦ D.combDir x₀.1 = w),
          ∑ h ∈ (hSupport f w x).filter (fun h ↦ (a - h) • w + b • dualVec w ∈ planarCoset q x₀.1),
            if B_per ⟨(w, b), Finset.mem_product.mpr ⟨hw, hb_box⟩⟩ m x₀
                (intModFin D.hq (a - h))
              then f (x + h • w) else 0 : ℤ) : ℝ) := by
      rw [← Finset.sum_attach D.nf.combCosets, Int.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
      split_ifs with hdir
      · rw [Int.cast_sum]; refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hycos : y - h • w ∈ planarCoset q x₀.1 := by
          rw [hy_basis]; exact (wedge_div_eq_m_add_kShift D hw_prim (Finset.mem_filter.mp hh).2).1
        have hrx : rep (y - h • w) = x₀.1 := boxRep_eq D.hq
          (D.nf.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ x₀.2)) hycos
        have hwed_y : wedge w (y - h • w) = b + m * (q : ℤ) := by
          rw [hy_basis, wedge_sub_right, wedge_add_right, wedge_zsmul_right, wedge_zsmul_right,
            wedge_zsmul_right, wedge_self, wedge_dualVec hw_prim]; ring
        have hwed_d : -wedge (dualVec w) (y - h • w) = (a - h) + n * (q : ℤ) := by
          rw [hy_basis, wedge_sub_right, wedge_add_right, wedge_zsmul_right, wedge_zsmul_right,
            wedge_zsmul_right, wedge_self, wedge_swap, wedge_dualVec hw_prim]; ring
        have hb_eq : sRem (b + m * (q : ℤ)) = b := by rw [hsRem_add, hsRem_of_mem hb_box]
        have hm_eq : sQuo (b + m * (q : ℤ)) = m := by
          rw [hsQuo_add, hsQuo_of_mem hb_box, zero_add]
        have hcb : combBool x₀ (y - h • w) =
            B_per ⟨(w, b), Finset.mem_product.mpr ⟨hw, hb_box⟩⟩ m x₀ (intModFin D.hq (a - h)) := by
          dsimp only [combBool]; simp only [hdir, hwed_y, hwed_d, hb_eq, hm_eq, intModFin_add_mul]
        rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [hrx]
        simp only [x₀.2, ↓reduceDIte, show (⟨x₀.1, x₀.2⟩ : D.nf.combCosets) = x₀ from rfl, hcb]
        simp only [hdir.symm, ↓reduceIte]; split_ifs <;> simp
      · refine Finset.sum_eq_zero fun h hh ↦ ?_
        have hycos : y - h • w ∈ planarCoset q x₀.1 := by
          rw [hy_basis]; exact (wedge_div_eq_m_add_kShift D hw_prim (Finset.mem_filter.mp hh).2).1
        have hrx : rep (y - h • w) = x₀.1 := boxRep_eq D.hq
          (D.nf.union_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ x₀.2)) hycos
        rw [mkBoundedFun_apply]; dsimp only [φQ_fn]; rw [hrx]; simp [x₀.2, Ne.symm hdir]
    rw [hz_sum, add_zero, he_sum, hc_sum]; linarith
  exact exists_periodic_indicator_of_rat_ansatz D ΦQ φQ hφQ_per hind htog

end Papers.arxiv_2505_06757
