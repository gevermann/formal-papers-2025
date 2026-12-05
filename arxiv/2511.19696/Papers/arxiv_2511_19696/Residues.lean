module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides Kontogeorgis, Orestis Lygdas, "On
   the de Rham cohomology of cyclic covers", arXiv:2511.19696, https://arxiv.org/abs/2511.19696.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.FieldTheory.ArtinSchreier.Basic
public import TauCeti.FieldTheory.Finite.PowerSums
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.Independence
public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Differential.Regular
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.Kummer.Cyclic
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Residues, Trace-Residue Formula, Cyclic Traces, and Polynomial Truncations

This module establishes the shared differential-residue, Galois trace, and polynomial truncation
tools for `arXiv:2511.19696` ("On the de Rham cohomology of cyclic covers").

## Main declarations

* `Papers.«arxiv-2511.19696».kaehlerResidue_eq_zero_of_mem_range_map`,
  `Papers.«arxiv-2511.19696».kaehlerResidue_D`, and
  `Papers.«arxiv-2511.19696».kaehlerResidue_inv_mul_D`: Serre's residue rules for regular
  differentials, exact differentials `dg`, and logarithmic derivatives `dg / g`
  (`\label{sec:Kumm}`, §2.2).
* `Papers.«arxiv-2511.19696».kaehlerTrace` and
  `Papers.«arxiv-2511.19696».finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace`: Kähler trace
  and Serre's trace-residue identity `∑_{Q ∣ P} Res_Q(ω) = Res_P(Tr_{F/E}(ω))`.
* `Papers.«arxiv-2511.19696».kaehlerResidue_infty_zpow_mul_D_X`: evaluation of
  `Res_∞(x^m dx)` at `-1` for `m = -1` and `0` otherwise.
* `Papers.«arxiv-2511.19696».trace_zpow_eq_zero_of_kummer` and
  `Papers.«arxiv-2511.19696».trace_pow_eq_of_artinSchreier`: field-trace identities for powers of
  the cyclic generator in Kummer and Artin–Schreier extensions.
* `Papers.«arxiv-2511.19696».polyTruncLE`, `polyTruncGT`, `polyTruncLT`, `polyTruncGE`:
  polynomial degree-cutoff operators `h^{\le m}`, `h^{> m}`, `h^{< m}`, `h^{\ge m}`.

## Source correspondence

* `DeRhamCohomologyCyclicCovers-Part1.tex` (§2.2 L424–453, §2.3 L529, §3.2 L734–758, §3.3 L804).
-/

public section

open TauCeti Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2511_19696

section Residues

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Serre's second residue rule: a Kähler differential regular at a rational place `P` has
residue `0` at `P`. -/
theorem kaehlerResidue_eq_zero_of_mem_range_map [PerfectField k] (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) {ω : Ω[F⁄k]}
    (hω : ω ∈ (KaehlerDifferential.map k k P.integers F).range) :
    P.kaehlerResidueOfPerfectField hP hF ω = 0 := by
  have h := (Place.mem_range_map_iff_forall_kaehlerResidueOfPerfectField_smul_eq_zero
    P hP hF ω).mp hω 1 P.integers.one_mem
  simpa using h

/-- Serre's third residue rule: the residue of an exact Kähler differential `dg` vanishes at
every rational place `P`. -/
theorem kaehlerResidue_D [PerfectField k] (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) (g : F) :
    P.kaehlerResidueOfPerfectField hP hF (KaehlerDifferential.D k F g) = 0 :=
  P.kaehlerResidueOfPerfectField_D hP hF g

/-- Serre's fourth residue rule: at any rational place `P` over a perfect field,
`Res_P(dg / g) = v_P(g)` for every nonzero `g : F`. -/
theorem kaehlerResidue_inv_mul_D [PerfectField k] (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) {g : F} (hg : g ≠ 0) :
    P.kaehlerResidueOfPerfectField hP hF (g⁻¹ • KaehlerDifferential.D k F g) = (P.ord g : k) := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF ht
  have _ := P.isSeparable_residueField_of_degree_eq_one hP
  let z : F := g⁻¹ * derivativeOfSeparating htr g
  have hω : g⁻¹ • KaehlerDifferential.D k F g = z • KaehlerDifferential.D k F t := by
    rw [← derivativeOfSeparating_smul_D htr g, smul_smul]
  rw [hω, P.kaehlerResidueOfPerfectField_smul_D hP ht hF z]
  have hnorm := P.normalized_entry_sub_mem_filtration_one ht htr hg 1
  simp only [pow_one, Function.iterate_one, descPochhammer_one, eval_X] at hnorm
  have ht0 : t ≠ 0 := fun ht0 ↦ by simp [ht0] at ht
  have hti : t⁻¹ ∈ P.filtration (-1) := by
    simpa [ht] using P.mem_filtration_ord t⁻¹
  have hmul : t⁻¹ * (t * z - (P.ord g : F)) ∈ P.filtration 0 := by
    have hmul' : t⁻¹ * (t * z - (P.ord g : F)) ∈ P.filtration (-1 + 1) := by
      simpa only [z] using P.mul_mem_filtration hti hnorm
    simpa only [neg_add_cancel] using hmul'
  rw [Place.mem_filtration_zero_iff] at hmul
  have hsub : z - (P.ord g : k) • t⁻¹ ∈ P.integers := by
    convert hmul using 1
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul, Algebra.smul_def,
      map_intCast, mul_comm]
  rw [P.residue_eq_of_sub_mem_integers hP ht hsub, map_smul, P.residue_inv_uniformizer,
    smul_eq_mul, mul_one]

/-- At the place at infinity of `k(x)`, `Res_∞(x^m dx)` equals `-1` if `m = -1` and `0`
otherwise. -/
theorem kaehlerResidue_infty_zpow_mul_D_X [PerfectField k] (m : ℤ) :
    (Place.infty k).kaehlerResidueOfPerfectField (Place.degree_infty k)
        (IsFunctionField.ratFunc k)
        ((RatFunc.X : RatFunc k) ^ m • KaehlerDifferential.D k (RatFunc k) RatFunc.X) =
      if m = -1 then (-1 : k) else 0 := by
  let t : RatFunc k := (RatFunc.X : RatFunc k)⁻¹
  have ht : (Place.infty k).ord t = 1 := Place.ord_infty_inv_X
  obtain ⟨htr, hsep⟩ :=
    (Place.infty k).transcendental_and_isSeparable_adjoin_of_ord_eq_one
      (IsFunctionField.ratFunc k) ht
  have hXt : (RatFunc.X : RatFunc k) * t = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero
  have hD : KaehlerDifferential.D k (RatFunc k) RatFunc.X =
      (-((RatFunc.X : RatFunc k) ^ 2)) • KaehlerDifferential.D k (RatFunc k) t := by
    have h0 : KaehlerDifferential.D k (RatFunc k) ((RatFunc.X : RatFunc k) * t) = 0 := by
      rw [hXt, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h0
    have ht0 : t ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
    have hD' := congrArg ((t⁻¹ : RatFunc k) • ·) h0
    simp only [smul_add, smul_smul, smul_zero] at hD'
    have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
    have h2 : t⁻¹ * (RatFunc.X : RatFunc k) = (RatFunc.X : RatFunc k) ^ 2 := by
      simp [t, sq]
    rw [h1, h2, one_smul] at hD'
    exact (eq_neg_of_add_eq_zero_right hD').trans (neg_smul _ _).symm
  have hsmul : (RatFunc.X : RatFunc k) ^ m • KaehlerDifferential.D k (RatFunc k) RatFunc.X =
      (-(t ^ (-(m + 2)))) • KaehlerDifferential.D k (RatFunc k) t := by
    rw [hD, smul_smul, mul_neg]
    congr 1
    simp only [t, inv_zpow, zpow_neg, inv_inv]
    rw [neg_inj, ← zpow_natCast, ← zpow_add₀ (RatFunc.X_ne_zero (K := k))]
    rfl
  rw [hsmul, (Place.infty k).kaehlerResidueOfPerfectField_smul_D (Place.degree_infty k) ht
    (IsFunctionField.ratFunc k), map_neg, Place.residue_zpow_uniformizer]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · simp

/-- At the place at infinity of `k(x)`, `Res_∞(dx / x) = -1`. -/
@[simp]
theorem kaehlerResidue_infty_inv_X_mul_D_X [PerfectField k] :
    (Place.infty k).kaehlerResidueOfPerfectField (Place.degree_infty k)
        (IsFunctionField.ratFunc k)
        ((RatFunc.X : RatFunc k)⁻¹ • KaehlerDifferential.D k (RatFunc k) RatFunc.X) =
      (-1 : k) := by
  simpa using kaehlerResidue_infty_zpow_mul_D_X (k := k) (-1)

end Residues

section KaehlerTrace

variable {k E F : Type*} [Field k] [Field E] [Field F]
variable [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]

/-- If `E / k(x)` and `F / E` are separable extensions and `x` is transcendental over `k`, then
`F` is separable over `k(x)` via the embedding `E → F`. -/
theorem isSeparable_adjoin_algebraMap {x : E} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ E] [Algebra.IsSeparable E F] :
    Algebra.IsSeparable k⟮algebraMap E F x⟯ F := by
  have hxF : Transcendental k (algebraMap E F x) :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := ratFuncAlgebraOfTranscendental hxF
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental hxF
  have _ := isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap (F' := F) hx
  have _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  have hsep : Algebra.IsSeparable (RatFunc k) F :=
    Algebra.IsSeparable.trans (RatFunc k) E F
  rw [← algebraMap_ratFuncAlgebraOfTranscendental_X hxF]
  exact isSeparable_adjoin_algebraMap_X_iff.mpr hsep

/-- The trace of a Kähler differential from `F` down to `E` with respect to a separating element
`x : E`, sending `f dx` to `(Tr_{F/E} f) dx`. -/
noncomputable def kaehlerTrace [Algebra.IsSeparable E F]
    {x : E} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ E] :
    Ω[F⁄k] →ₗ[k] Ω[E⁄k] where
  toFun ω :=
    let hxF : Transcendental k (algebraMap E F x) :=
      (transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx
    let _ := isSeparable_adjoin_algebraMap (k := k) (E := E) (F := F) hx
    (Algebra.trace E F ((kaehlerBasisOfSeparating hxF).coord () ω)) •
      KaehlerDifferential.D k E x
  map_add' ω₁ ω₂ := by
    simp only [map_add, add_smul]
  map_smul' c ω := by
    simp only [RingHom.id_apply]
    have hxF : Transcendental k (algebraMap E F x) :=
      (transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx
    let _ := isSeparable_adjoin_algebraMap (k := k) (E := E) (F := F) hx
    have hcoord : (kaehlerBasisOfSeparating hxF).coord () (c • ω) =
        (algebraMap k E c) • (kaehlerBasisOfSeparating hxF).coord () ω := by
      rw [← IsScalarTower.algebraMap_smul F c ω, map_smul, smul_eq_mul,
        Algebra.smul_def, ← IsScalarTower.algebraMap_apply k E F c]
    rw [hcoord, LinearMap.map_smul, IsScalarTower.algebraMap_smul E c, smul_assoc]

/-- Evaluating the Kähler trace on `f dx` gives `(Tr_{F/E} f) dx`. -/
@[simp]
theorem kaehlerTrace_smul_D [Algebra.IsSeparable E F]
    {x : E} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ E] (f : F) :
    kaehlerTrace (k := k) (E := E) (F := F) hx
        (f • KaehlerDifferential.D k F (algebraMap E F x)) =
      (Algebra.trace E F f) • KaehlerDifferential.D k E x := by
  have hxF : Transcendental k (algebraMap E F x) :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx
  let _ := isSeparable_adjoin_algebraMap (k := k) (E := E) (F := F) hx
  dsimp only [kaehlerTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← kaehlerBasisOfSeparating_apply hxF (), map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **Serre's trace-residue lemma** (`[SerreAlgGroupsClassFields, Lemma 4 no. 12]`): for a finite
separable extension `F / E` of function fields over an algebraically closed field `k` and any place
`P` of `E`, the sum of residues at places `Q` of `F` above `P` equals the residue at `P` of the
Kähler trace `Tr_{F/E}(ω)`. -/
theorem finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace [IsAlgClosed k]
    (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    {x : E} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ E]
    (P : Place k E) (ω : Ω[F⁄k]) :
    ∑ᶠ (Q : Place k F) (_ : Q.restrict k E = P),
        Q.kaehlerResidueOfPerfectField
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF ω =
      P.kaehlerResidueOfPerfectField
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hE
        (kaehlerTrace (k := k) (E := E) (F := F) hx ω) := by
  have hxF : Transcendental k (algebraMap E F x) :=
    (transcendental_algebraMap_iff (algebraMap E F).injective).mpr hx
  let _ := isSeparable_adjoin_algebraMap (k := k) (E := E) (F := F) hx
  obtain ⟨f, rfl⟩ : ∃ f : F, f • KaehlerDifferential.D k F (algebraMap E F x) = ω :=
    ⟨(kaehlerBasisOfSeparating hxF).coord () ω, by
      simpa using (kaehlerBasisOfSeparating hxF).sum_repr ω⟩
  rw [kaehlerTrace_smul_D]
  have hexE : IsIntegrallyClosedIn k E := isIntegrallyClosedIn_of_isAlgClosed
  have hexF : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have hQ (Q : Place k F) :
      Q.kaehlerResidueOfPerfectField
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF
          (f • KaehlerDifferential.D k F (algebraMap E F x)) =
        repartitionDualComponent
          (weilDifferentialOfSeparating hF hxF : Module.Dual k ↥(repartitionSpace k F)) Q f := by
    rw [Place.kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent hF hexF hxF
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
      (KaehlerDifferential.D k F (algebraMap E F x)) f,
      kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self]
  have hP :
      P.kaehlerResidueOfPerfectField
          (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hE
          (Algebra.trace E F f • KaehlerDifferential.D k E x) =
        repartitionDualComponent
          (weilDifferentialOfSeparating hE hx : Module.Dual k ↥(repartitionSpace k E)) P
          (Algebra.trace E F f) := by
    rw [Place.kaehlerResidueOfPerfectField_smul_eq_repartitionDualComponent hE hexE hx
      (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE)
      (KaehlerDifferential.D k E x) (Algebra.trace E F f),
      kaehlerDifferentialEquivWeilDifferentialOfSeparating_D_self]
  have hcotr :
      weilDifferentialCotrace k F hE hF (weilDifferentialOfSeparating hE hx) =
        weilDifferentialOfSeparating hF hxF := by
    let _ := ratFuncAlgebraOfTranscendental hx
    let _ := ratFuncAlgebraOfTranscendental hxF
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental hxF
    let _ := isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap (F' := F) hx
    let _ := isFunctionField_iff_functionField.mp hE
    let _ := isFunctionField_iff_functionField.mp hF
    let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
    let _ := isSeparable_ratFuncAlgebraOfTranscendental hxF
    rw [weilDifferentialOfSeparating_def hE hx, weilDifferentialOfSeparating_def hF hxF]
    exact weilDifferentialCotrace_weilDifferentialCotrace
      (IsFunctionField.ratFunc k) hE hF
      ⟨ratFuncWeilDifferential k, ratFuncWeilDifferential_mem k⟩
  simp_rw [hQ]
  rw [hP, ← hcotr]
  have htr := trace_finsum_repartitionDualComponent_weilDifferentialCotrace
    (k := k) (F := E) (k' := k) (F' := F) hE hF (weilDifferentialOfSeparating hE hx) P f
  simpa only [Algebra.trace_self_apply] using htr

/-- Finite-sum version of Serre's trace-residue identity over the exact fibre finset `S` above
`P`. -/
theorem sum_kaehlerResidueOfPerfectField_eq_kaehlerTrace [IsAlgClosed k]
    (hE : IsFunctionField k E) (hF : IsFunctionField k F)
    [FiniteDimensional E F] [Algebra.IsSeparable E F]
    {x : E} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ E]
    (P : Place k E) (ω : Ω[F⁄k])
    (S : Finset (Place k F)) (hS : ∀ Q : Place k F, Q ∈ S ↔ Q.restrict k E = P) :
    ∑ Q ∈ S,
        Q.kaehlerResidueOfPerfectField
          (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) hF ω =
      P.kaehlerResidueOfPerfectField
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) hE
        (kaehlerTrace (k := k) (E := E) (F := F) hx ω) := by
  classical
  rw [← finsum_kaehlerResidueOfPerfectField_eq_kaehlerTrace hE hF hx P ω]
  symm
  rw [finsum_eq_sum_of_support_subset (s := S)]
  · refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    simp [(hS Q).mp hQ]
  · intro Q hQ
    rw [Function.mem_support, ne_eq] at hQ
    rw [Finset.mem_coe, hS]
    by_contra hne
    exact hQ (by simp [hne])

end KaehlerTrace

section CyclicTraces

/-- In a degree-`n` Kummer extension `F = E(y)` with `y^n ∈ E` and a primitive `n`-th root of
unity in `E`, the trace of `y^m` vanishes whenever `n ∤ m`. -/
theorem trace_zpow_eq_zero_of_kummer {E F : Type*} [Field E] [Field F] [Algebra E F]
    {y : F} {n : ℕ} (hn : 0 < n) (hgen : E⟮y⟯ = ⊤) (hy : y ^ n ∈ (algebraMap E F).range)
    {ζ : E} (hζ : IsPrimitiveRoot ζ n) (hfin : Module.finrank E F = n)
    {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    Algebra.trace E F (y ^ m) = 0 := by
  have _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, hb⟩ := hy
  have _ : IsGalois E F := isGalois_of_pow_eq_of_adjoin_eq_top hζ hb.symm hgen
  have _ : FiniteDimensional E F := Module.finite_of_finrank_pos (hfin ▸ hn)
  obtain ⟨g, hg, -, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hb.symm hgen
  rw [hfin, Nat.div_self hn, pow_one] at hgs
  let ζF : F := algebraMap E F ζ
  have hζF : IsPrimitiveRoot ζF n := hζ.map_of_injective (algebraMap E F).injective
  have htr : algebraMap E F (Algebra.trace E F (y ^ m)) =
      ζF ^ m * algebraMap E F (Algebra.trace E F (y ^ m)) := by
    rw [trace_eq_sum_automorphisms]
    conv_lhs =>
      rw [← Fintype.sum_equiv (Equiv.mulLeft g) (fun σ : Gal(F/E) ↦ (Equiv.mulLeft g σ) (y ^ m))
        (fun σ : Gal(F/E) ↦ σ (y ^ m)) (fun _ ↦ rfl)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg σ)
    have hcomm : g * σ = σ * g := by rw [← hk, ← zpow_one_add, ← zpow_add_one, add_comm]
    change (g * σ) (y ^ m) = _
    rw [hcomm, AlgEquiv.mul_apply, map_zpow₀, hgs, mul_zpow]
    have hfix : σ ζF = ζF := AlgEquiv.commutes σ ζ
    rw [map_mul, map_zpow₀, map_zpow₀, hfix]
  have hne1 : ζF ^ m ≠ 1 := by
    intro heq
    exact hm ((hζF.zpow_eq_one_iff_dvd m).mp heq)
  have hmul : (1 - ζF ^ m) * algebraMap E F (Algebra.trace E F (y ^ m)) = 0 := by
    linear_combination htr
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd (sub_eq_zero.mp h0).symm hne1
  · exact (algebraMap E F).injective (h0.trans (map_zero _).symm)

/-- In a degree-`p` Artin–Schreier extension `F = E(y)` with `y^p - y = u ∈ E` and `u` not of
the form `w^p - w`, the trace `Tr_{F/E}(y^m)` for `1 ≤ m ≤ 2p - 3` equals `-1` if `m = p - 1`
and `0` otherwise. -/
theorem trace_pow_eq_of_artinSchreier {E F : Type*} [Field E] [Field F] [Algebra E F]
    (p : ℕ) [hp : Fact p.Prime] [CharP E p] [CharP F p]
    {y : F} {u : E} (hgen : E⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap E F u)
    (hu : ∀ w : E, w ^ p - w ≠ u) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * (p - 1) - 1) :
    Algebra.trace E F (y ^ m) = if m = p - 1 then -1 else 0 := by
  classical
  have _ : FiniteDimensional E F := by
    have _ := ArtinSchreier.isSplittingField hy hgen
    exact IsSplittingField.finiteDimensional F (X ^ p - X - C u)
  have _ : IsGalois E F := ArtinSchreier.isGalois hy hgen
  let e := ArtinSchreier.autEquivZmod hy hgen hu
  apply (algebraMap E F).injective
  rw [trace_eq_sum_automorphisms]
  have hsum_aut : (∑ σ : Gal(F/E), σ (y ^ m)) =
      ∑ c : ZMod p, (y + ZMod.castHom (dvd_refl p) F c) ^ m := by
    refine Fintype.sum_equiv (e.toEquiv.trans Multiplicative.toAdd) _ _ fun σ ↦ ?_
    have hσ : σ = e.symm (Multiplicative.ofAdd (e σ).toAdd) := by simp
    have hσy : σ y = y + ZMod.castHom (dvd_refl p) F (e σ).toAdd := by
      conv_lhs => rw [hσ]
      rw [ZMod.castHom_apply]
      exact ArtinSchreier.autEquivZmod_symm_apply hy hgen hu (e σ)
    rw [map_pow, hσy]
    rfl
  rw [hsum_aut]
  have hbinom : ∀ c : ZMod p, (y + ZMod.castHom (dvd_refl p) F c) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : F) * y ^ (m - j) * (ZMod.castHom (dvd_refl p) F c) ^ j := by
    intro c
    rw [add_comm y, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hbinom]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (m + 1),
      (∑ c : ZMod p, (m.choose j : F) * y ^ (m - j) * (ZMod.castHom (dvd_refl p) F c) ^ j) =
        (m.choose j : F) * y ^ (m - j) *
          (ZMod.castHom (dvd_refl p) F (∑ c : ZMod p, c ^ j)) := by
    intro j _
    rw [← Finset.mul_sum]
    congr 1
    simp only [map_sum, map_pow]
  rw [Finset.sum_congr rfl hinner]
  have hp2 : 2 ≤ p := hp.out.two_le
  have hsum_zmod : ∀ j ∈ Finset.range (m + 1),
      (∑ c : ZMod p, c ^ j) = if j = p - 1 then (-1 : ZMod p) else 0 := by
    intro j hj
    have hjlt : j < 2 * (Fintype.card (ZMod p) - 1) := by
      rw [ZMod.card]
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    simpa [ZMod.card] using TauCeti.FiniteField.sum_pow_of_lt (F := ZMod p) hjlt
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (m.choose j : F) * y ^ (m - j) * (ZMod.castHom (dvd_refl p) F (∑ c : ZMod p, c ^ j)) =
        if j = p - 1 then -((m.choose (p - 1) : F) * y ^ (m - (p - 1))) else 0 := by
    intro j hj
    rw [hsum_zmod j hj]
    split_ifs with hjp
    · subst hjp
      simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hmp : m = p - 1
  · subst hmp
    simp
  · simp only [hmp, ↓reduceIte, map_zero]
    split_ifs with hlt
    · have hdvd : p ∣ m.choose (p - 1) :=
        Nat.Prime.dvd_choose hp.out (by omega) (by omega) (by omega)
      have hzero : (m.choose (p - 1) : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd
      simp [hzero]
    · rfl

end CyclicTraces

section PolyTrunc

variable {k : Type*} [Semiring k]

/-- Sum of monomials of `h` of degree at most `m` (`h^{\le m}`). -/
noncomputable def polyTruncLE (h : k[X]) (m : ℕ) : k[X] :=
  ∑ i ∈ h.support.filter (· ≤ m), Polynomial.monomial i (h.coeff i)

/-- Sum of monomials of `h` of degree strictly greater than `m` (`h^{> m}`). -/
noncomputable def polyTruncGT (h : k[X]) (m : ℕ) : k[X] :=
  ∑ i ∈ h.support.filter (m < ·), Polynomial.monomial i (h.coeff i)

/-- Sum of monomials of `h` of degree strictly less than `m` (`h^{< m}`). -/
noncomputable def polyTruncLT (h : k[X]) (m : ℕ) : k[X] :=
  ∑ i ∈ h.support.filter (· < m), Polynomial.monomial i (h.coeff i)

/-- Sum of monomials of `h` of degree at least `m` (`h^{\ge m}`). -/
noncomputable def polyTruncGE (h : k[X]) (m : ℕ) : k[X] :=
  ∑ i ∈ h.support.filter (m ≤ ·), Polynomial.monomial i (h.coeff i)

private lemma coeff_polyTruncFilter (p : ℕ → Prop) [DecidablePred p] (h : k[X]) (i : ℕ) :
    (∑ d ∈ h.support.filter p, Polynomial.monomial d (h.coeff d)).coeff i =
      if p i then h.coeff i else 0 := by
  classical
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → k[X]),
      (∑ d ∈ s, f d).coeff i = ∑ d ∈ s, (f d).coeff i := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hsum]
  simp_rw [coeff_monomial]
  by_cases hi : i ∈ h.support
  · by_cases hpi : p i
    · rw [Finset.sum_eq_single i]
      · simp [hpi]
      · intro b _ hbi
        simp [hbi]
      · intro hni
        exact absurd (Finset.mem_filter.mpr ⟨hi, hpi⟩) hni
    · simp only [hpi, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbi : b ≠ i := fun hbe ↦ hpi (hbe ▸ (Finset.mem_filter.mp hb).2)
      simp [hbi]
  · have hc0 : h.coeff i = 0 := notMem_support_iff.mp hi
    rw [Finset.sum_eq_zero]
    · simp [hc0]
    · intro b hb
      have hbi : b ≠ i := fun hbe ↦ hi (hbe ▸ (Finset.mem_filter.mp hb).1)
      simp [hbi]

@[simp]
theorem coeff_polyTruncLE (h : k[X]) (m i : ℕ) :
    (polyTruncLE h m).coeff i = if i ≤ m then h.coeff i else 0 :=
  coeff_polyTruncFilter (· ≤ m) h i

@[simp]
theorem coeff_polyTruncGT (h : k[X]) (m i : ℕ) :
    (polyTruncGT h m).coeff i = if m < i then h.coeff i else 0 :=
  coeff_polyTruncFilter (m < ·) h i

@[simp]
theorem coeff_polyTruncLT (h : k[X]) (m i : ℕ) :
    (polyTruncLT h m).coeff i = if i < m then h.coeff i else 0 :=
  coeff_polyTruncFilter (· < m) h i

@[simp]
theorem coeff_polyTruncGE (h : k[X]) (m i : ℕ) :
    (polyTruncGE h m).coeff i = if m ≤ i then h.coeff i else 0 :=
  coeff_polyTruncFilter (m ≤ ·) h i

/-- Splitting a polynomial at degree `m`: `h^{\le m} + h^{> m} = h`. -/
@[simp]
theorem polyTruncLE_add_polyTruncGT (h : k[X]) (m : ℕ) :
    polyTruncLE h m + polyTruncGT h m = h := by
  ext i
  rw [coeff_add, coeff_polyTruncLE, coeff_polyTruncGT]
  by_cases hi : i ≤ m
  · have hnot : ¬ m < i := Nat.not_lt.mpr hi
    simp [hi, hnot]
  · have hlt : m < i := Nat.lt_of_not_le hi
    simp [hi, hlt]

/-- Splitting a polynomial at degree `m`: `h^{< m} + h^{\ge m} = h`. -/
@[simp]
theorem polyTruncLT_add_polyTruncGE (h : k[X]) (m : ℕ) :
    polyTruncLT h m + polyTruncGE h m = h := by
  ext i
  rw [coeff_add, coeff_polyTruncLT, coeff_polyTruncGE]
  by_cases hi : i < m
  · have hnot : ¬ m ≤ i := Nat.not_le.mpr hi
    simp [hi, hnot]
  · have hle : m ≤ i := Nat.le_of_not_lt hi
    simp [hi, hle]

/-- `polyTruncLE h m` has degree at most `m`. -/
theorem natDegree_polyTruncLE_le (h : k[X]) (m : ℕ) :
    (polyTruncLE h m).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [coeff_polyTruncLE, ite_eq_right]
  intro hle
  omega

/-- `polyTruncLT h m` has degree at most `m - 1` (and `< m` when `0 < m`). -/
theorem natDegree_polyTruncLT_lt (h : k[X]) {m : ℕ} (hm : 0 < m) :
    (polyTruncLT h m).natDegree < m := by
  have hle : (polyTruncLT h m).natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_polyTruncLT, ite_eq_right]
    intro hlt
    omega
  omega

/-- `polyTruncLT h (m + 1) = polyTruncLE h m`. -/
theorem polyTruncLT_succ (h : k[X]) (m : ℕ) :
    polyTruncLT h (m + 1) = polyTruncLE h m := by
  ext i
  rw [coeff_polyTruncLT, coeff_polyTruncLE]
  simp

/-- If the degree-`m` coefficient of `h` vanishes, then `h^{< m + 1} = h^{< m}`. -/
theorem polyTruncLT_succ_of_coeff_eq_zero {h : k[X]} {m : ℕ} (hm : h.coeff m = 0) :
    polyTruncLT h (m + 1) = polyTruncLT h m := by
  ext i
  rw [coeff_polyTruncLT, coeff_polyTruncLT]
  rcases Nat.lt_trichotomy i m with hi | rfl | hi
  · simp [hi, Nat.lt_succ_of_lt hi]
  · simp [hm]
  · have h1 : ¬ i < m + 1 := by omega
    have h2 : ¬ i < m := by omega
    simp [h1, h2]

/-- `X ^ (m + 1)` divides `polyTruncGT h m`. -/
theorem X_pow_succ_dvd_polyTruncGT (h : k[X]) (m : ℕ) :
    Polynomial.X ^ (m + 1) ∣ polyTruncGT h m := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [coeff_polyTruncGT, ite_eq_right]
  intro hgt
  omega

/-- `X ^ m` divides `polyTruncGE h m`. -/
theorem X_pow_dvd_polyTruncGE (h : k[X]) (m : ℕ) :
    Polynomial.X ^ m ∣ polyTruncGE h m := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [coeff_polyTruncGE, ite_eq_right]
  intro hle
  omega

end PolyTrunc

end Papers.arxiv_2511_19696
