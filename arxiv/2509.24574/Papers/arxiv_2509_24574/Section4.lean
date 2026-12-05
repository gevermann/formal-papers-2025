module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.Section3Setup

/-!
# Whittaker Modules Associated to $(\mathfrak{g}, \mathfrak{g}_{-1})$

Formalization of Section 2.2 (for $\mathfrak{g}_{-1}$) and Section 4 (lines 751–1054) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Definitions and Results

* `GeZeroDeg`, `gGeZeroBasis`, `gNegOneBasis`, `gNegOnePBWBasis`: ordered bases for
  $\mathfrak{g}_{\ge 0}$, $\mathfrak{g}_{-1}$, and the PBW basis of
  $W(\mathfrak{g}_{-1}, \varphi)$ indexed by `PBWMode GeZeroDeg →₀ ℕ`.
* `gNegOneWhittakerPair`: $(\mathfrak{g}, \mathfrak{g}_{-1})$ is a Whittaker pair.
* `gNegOneModeFun`: the induced linear functional $\varphi \in \mathcal{A}^*$ sending
  $t^n \mapsto \varphi(\mathrm{d}_{-1} \otimes t^n)$.
* `isReducible_gNegOne_of_mem_expPolySubmodule` (**Proposition 4.2**):
  if $\varphi \in \mathcal{E}$, then $W(\mathfrak{g}_{-1}, \varphi)$ is reducible.
* `shiftNegOne_smul_pbwBasis_pos` (**Lemma 4.3**) and
  `shiftNegOne_smul_pbwBasis_zero` (**Lemma 4.4**): leading-term and mode
  support analysis for $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u$ on PBW basis elements.
* `eq_zero_or_degSet_eq_singleton_zero_of_mem_whittakerSpace` (**Proposition 4.5**): any
  non-scalar Whittaker vector in $W(\mathfrak{g}_{-1}, \varphi)$ is
  supported purely at degree $0$.
* `whittakerSpace_le_span_of_not_mem_expPolySubmodule` (**Proposition 4.6**): if $\varphi \notin
  \mathcal{E}$, then
  $W(\mathfrak{g}_{-1}, \varphi)_\varphi = \mathbb{C} v_\varphi$.
* `isIrreducible_universalWhittakerModule_gNegOne_iff` and
  `isSimpleModule_universalWhittakerModule_gNegOne_iff` (**Theorem 4.1**): $W(\mathfrak{g}_{-1},
  \varphi)$ is simple if and only if
  $\varphi \notin \mathcal{E}$.
* `prod_DPoly_mem_whittakerSpace_gNegOne` (**Proposition 4.7**): for $\varphi \in \mathcal{E}$
  and $f_1, \dots, f_s \in \mathrm{Ann}(\varphi)$,
  $\prod_{i=1}^s \mathrm{D}(0, f_i) v_\varphi \in W(\mathfrak{g}_{-1}, \varphi)_\varphi$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra

/-! ### 1. Setup for $(\mathfrak{g}, \mathfrak{g}_{-1})$ -/

/-- Degree indices $r \ge 0$ for the complementary submodule $\mathfrak{g}_{\ge 0}$. -/
abbrev GeZeroDeg := {r : ℤ // 0 ≤ r}

private noncomputable def basisOfSubmoduleSpanSec4 {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) :
    Module.Basis s ℂ (Submodule.span ℂ (b '' s)) :=
  (Module.Basis.span
    (b.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (Set.image_eq_range b s).symm))

private lemma coe_basisOfSubmoduleSpanSec4 {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) (x : s) :
    (basisOfSubmoduleSpanSec4 b s x : M) = b x.1 := by
  simp only [basisOfSubmoduleSpanSec4, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]
  rfl

private lemma gGeZeroSubmodule_eq_span :
    gGeZeroSubmodule = Submodule.span ℂ (loopWittBasis '' {p : WittIndex × ℤ | 0 ≤ p.1.1}) := by
  apply le_antisymm
  · rw [gGeZeroSubmodule_def, Submodule.span_le]
    rintro _ ⟨n, hn, k, hn0, rfl⟩
    exact Submodule.subset_span ⟨(⟨n, hn⟩, k), hn0, loopWittBasis_apply _⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨n, hn⟩, k⟩, hn0, rfl⟩
    rw [loopWittBasis_apply]
    exact D_mem_gGeZeroSubmodule hn hn0 k

private lemma gNegOne_eq_span :
    (gNegOne : Submodule ℂ LoopWitt) =
      Submodule.span ℂ (loopWittBasis '' {p : WittIndex × ℤ | p.1.1 = -1}) := by
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(⟨-1, by omega⟩, k), rfl, loopWittBasis_apply _⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨n, hn⟩, k⟩, hn1, rfl⟩
    simp only [Set.mem_ofPred_eq] at hn1
    subst hn1
    rw [loopWittBasis_apply]
    exact D_negOne_mem_gNegOne k

/-- Ordered `ℂ`-basis of $\mathfrak{g}_{\ge 0}$ indexed by `PBWMode GeZeroDeg`. -/
noncomputable def gGeZeroBasis : Module.Basis (PBWMode GeZeroDeg) ℂ gGeZeroSubmodule :=
  let eSub := basisOfSubmoduleSpanSec4 loopWittBasis {p : WittIndex × ℤ | 0 ≤ p.1.1}
  let eDom : PBWMode GeZeroDeg ≃ {p : WittIndex × ℤ | 0 ≤ p.1.1} :=
    { toFun := fun x ↦ ⟨(⟨x.deg.1, by have := x.deg.2; omega⟩, x.mode), x.deg.2⟩
      invFun := fun p ↦ ⟨⟨p.1.1.1, p.2⟩, p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  (eSub.reindex eDom.symm).map (LinearEquiv.ofEq _ _ gGeZeroSubmodule_eq_span.symm)

theorem coe_gGeZeroBasis (x : PBWMode GeZeroDeg) :
    (gGeZeroBasis x : LoopWitt) = D x.deg.1 (by have := x.deg.2; omega) x.mode := by
  rw [gGeZeroBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSec4,
    loopWittBasis_apply]
  rfl

/-- Ordered `ℂ`-basis of $\mathfrak{g}_{-1}$ indexed by `ℤ`. -/
noncomputable def gNegOneBasis : Module.Basis ℤ ℂ gNegOne :=
  let eSub := basisOfSubmoduleSpanSec4 loopWittBasis {p : WittIndex × ℤ | p.1.1 = -1}
  let eDom : ℤ ≃ {p : WittIndex × ℤ | p.1.1 = -1} :=
    { toFun := fun k ↦ ⟨(⟨-1, by omega⟩, k), rfl⟩
      invFun := fun p ↦ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨n, hn⟩, k⟩, hn1⟩ ↦ by
        simp only [Set.mem_ofPred_eq] at hn1
        subst hn1
        rfl }
  (eSub.reindex eDom.symm).map (LinearEquiv.ofEq _ _ gNegOne_eq_span.symm)

theorem coe_gNegOneBasis (k : ℤ) :
    (gNegOneBasis k : LoopWitt) = D (-1) (by omega) k := by
  rw [gNegOneBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanSec4,
    loopWittBasis_apply]
  rfl

/-- The PBW basis of $W(\mathfrak{g}_{-1}, \varphi)$ indexed by `PBWMode GeZeroDeg →₀ ℕ`. -/
noncomputable def gNegOnePBWBasis (φ : WhittakerFunction gNegOne) :
    Module.Basis (PBWMode GeZeroDeg →₀ ℕ) ℂ (UniversalWhittakerModule gNegOne φ) :=
  pbwBasisVec gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis

theorem gNegOnePBWBasis_apply (φ : WhittakerFunction gNegOne)
    (α : PBWMode GeZeroDeg →₀ ℕ) :
    gNegOnePBWBasis φ α =
      pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
        (α.toMultiset.sort (· ≤ ·)) • whittakerGen gNegOne φ :=
  pbwBasisVec_apply gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis α

@[simp]
theorem gNegOnePBWBasis_zero (φ : WhittakerFunction gNegOne) :
    gNegOnePBWBasis φ 0 = whittakerGen gNegOne φ :=
  pbwBasisVec_zero gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis

private noncomputable def loopWittDegLe (d : ℤ) : Submodule ℂ LoopWitt :=
  Submodule.span ℂ
    {x : LoopWitt | ∃ (n : ℤ) (hn : -1 ≤ n) (k : ℤ), n ≤ d ∧ x = D n hn k}

private lemma D_mem_loopWittDegLe {d n : ℤ} (hn : -1 ≤ n) (hd : n ≤ d) (k : ℤ) :
    D n hn k ∈ loopWittDegLe d :=
  Submodule.subset_span ⟨n, hn, k, hd, rfl⟩

private lemma loopWittDegLe_negOne_le_gNegOne :
    loopWittDegLe (-1) ≤ (gNegOne : Submodule ℂ LoopWitt) := by
  rw [loopWittDegLe, Submodule.span_le]
  rintro _ ⟨n, hn, k, hnd, rfl⟩
  have hneq : n = -1 := by omega
  subst hneq
  exact D_negOne_mem_gNegOne k

private lemma lie_D_negOne_mem_loopWittDegLe {d : ℤ} (k : ℤ) {y : LoopWitt}
    (hy : y ∈ loopWittDegLe d) :
    ⁅D (-1) (by omega) k, y⁆ ∈ loopWittDegLe (d - 1) := by
  induction hy using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨n, hn, l, hnd, rfl⟩
    rw [lie_D]
    split_ifs with hmn
    · rw [← Int.cast_smul_eq_zsmul ℂ (n - (-1))]
      exact Submodule.smul_mem (loopWittDegLe (d - 1)) ((n - (-1) : ℤ) : ℂ)
        (D_mem_loopWittDegLe hmn (by omega) (k + l))
    · exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih

private lemma lie_gNegOne_mem_loopWittDegLe {d : ℤ} {x y : LoopWitt}
    (hx : x ∈ gNegOne) (hy : y ∈ loopWittDegLe d) :
    ⁅x, y⁆ ∈ loopWittDegLe (d - 1) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨k, rfl⟩
    exact lie_D_negOne_mem_loopWittDegLe k hy
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

private lemma foldr_bracket_mk_gNegOne (xs : List gNegOne) (z : LoopWitt) :
    xs.foldr (fun (x : gNegOne) (q : LoopWitt ⧸ gNegOne.toLieSubmodule) ↦ ⁅x, q⁆)
        (Submodule.Quotient.mk z : LoopWitt ⧸ gNegOne.toLieSubmodule) =
      Submodule.Quotient.mk
        (xs.foldr (fun (x : gNegOne) (t : LoopWitt) ↦ ⁅(x : LoopWitt), t⁆) z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    rfl

private lemma foldr_gNegOne_mem_loopWittDegLe (xs : List gNegOne) {d : ℤ} {z : LoopWitt}
    (hz : z ∈ loopWittDegLe d) :
    xs.foldr (fun (x : gNegOne) (t : LoopWitt) ↦ ⁅(x : LoopWitt), t⁆) z ∈
      loopWittDegLe (d - (xs.length : ℤ)) := by
  induction xs with
  | nil => simpa using hz
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    have hmem := lie_gNegOne_mem_loopWittDegLe x.property ih
    have heq : d - (xs.length : ℤ) - 1 = d - ((xs.length + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rwa [heq] at hmem

/-- **Section 2.2**: $(\mathfrak{g}, \mathfrak{g}_{-1})$ is a Whittaker pair. -/
theorem gNegOneWhittakerPair : IsWhittakerPair LoopWitt gNegOne := by
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let m : ℕ := (loopWittBasis.repr z).support.sup fun p ↦ (p.1.1 + 1).toNat
    let d : ℤ := (m : ℤ) - 1
    have hz_mem : z ∈ loopWittDegLe d := by
      rw [← loopWittBasis.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem (loopWittDegLe d) fun p hp ↦
        Submodule.smul_mem (loopWittDegLe d) _ ?_
      rw [loopWittBasis_apply]
      have hp_le : (p.1.1 + 1).toNat ≤ m :=
        Finset.le_sup (f := fun q : WittIndex × ℤ ↦ (q.1.1 + 1).toNat) hp
      have hp_ge : p.1.1 + 1 ≤ ((p.1.1 + 1).toNat : ℤ) := Int.self_le_toNat (p.1.1 + 1)
      exact D_mem_loopWittDegLe p.1.2 (by dsimp [d]; omega) p.2
    refine ⟨m, fun xs hxs ↦ ?_⟩
    rw [foldr_bracket_mk_gNegOne, Submodule.Quotient.mk_eq_zero]
    have hmem := foldr_gNegOne_mem_loopWittDegLe xs hz_mem
    rw [hxs] at hmem
    have hsub : loopWittDegLe (d - (m : ℤ)) ≤ loopWittDegLe (-1) := by
      rw [loopWittDegLe, Submodule.span_le]
      rintro _ ⟨n, hn, k, hnd, rfl⟩
      exact D_mem_loopWittDegLe hn (by dsimp [d] at hnd; omega) k
    exact loopWittDegLe_negOne_le_gNegOne (hsub hmem)
  · rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_iInf] at hx
    have hx1 := hx 1
    have hx1' : x ∈ (LieSubmodule.toSubmodule (⁅⊤, ⊤⁆ : LieIdeal ℂ gNegOne)) := hx1
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx1'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ Submodule.smul_mem _ c h1) hx1'
    rintro _ ⟨u, v, _, rfl⟩
    have hu : (u.1 : LoopWitt) ∈ Submodule.span ℂ
        {x : LoopWitt | ∃ k : ℤ, x = D (-1) (by omega) k} := u.1.2
    have hv : (v.1 : LoopWitt) ∈ Submodule.span ℂ
        {x : LoopWitt | ∃ k : ℤ, x = D (-1) (by omega) k} := v.1.2
    have hbr : ⁅(u.1 : LoopWitt), (v.1 : LoopWitt)⁆ = 0 := by
      refine Submodule.span_induction (p := fun a _ ↦ ⁅a, (v.1 : LoopWitt)⁆ = 0) ?_ (by simp)
        (fun _ _ _ _ ih1 ih2 ↦ by rw [add_lie, ih1, ih2, add_zero])
        (fun c _ _ ih ↦ by rw [smul_lie, ih, smul_zero]) hu
      rintro _ ⟨k, rfl⟩
      refine Submodule.span_induction (p := fun b _ ↦ ⁅D (-1) (by omega) k, b⁆ = 0) ?_ (by simp)
        (fun _ _ _ _ ih1 ih2 ↦ by rw [lie_add, ih1, ih2, add_zero])
        (fun c _ _ ih ↦ by rw [lie_smul, ih, smul_zero]) hv
      rintro _ ⟨l, rfl⟩
      rw [lie_D]
      simp
    have hzero : ⁅u.1, v.1⁆ = 0 := Subtype.ext hbr
    change ⁅u.1, v.1⁆ ∈ ⊥
    rw [hzero]
    exact Submodule.zero_mem _

/-- Section 4 (line 754): for any Whittaker function $\varphi : \mathfrak{g}_{-1} \to
\mathbb{C}$, the induced linear functional $\varphi \in \mathcal{A}^*$ defined by
$\varphi(t^n) = \varphi(\mathrm{d}_{-1} \otimes t^n)$. -/
noncomputable def gNegOneModeFun (φ : WhittakerFunction gNegOne) :
    LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun n : ℤ ↦
    φ.apply ⟨D (-1) (by omega) n, D_negOne_mem_gNegOne n⟩

@[simp]
theorem gNegOneModeFun_T (φ : WhittakerFunction gNegOne) (n : ℤ) :
    gNegOneModeFun φ (LaurentPolynomial.T n) =
      φ.apply ⟨D (-1) (by omega) n, D_negOne_mem_gNegOne n⟩ :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ n

/-! ### 2. Proposition 4.2 -/

/-- **Proposition 4.2**: if $\varphi \in \mathcal{E}$, then the
universal Whittaker module $W(\mathfrak{g}_{-1}, \varphi)$ is reducible. -/
theorem isReducible_gNegOne_of_mem_expPolySubmodule (φ : WhittakerFunction gNegOne)
    (hφ : gNegOneModeFun φ ∈ expPolySubmodule) :
    ¬ LieModule.IsIrreducible ℂ LoopWitt (UniversalWhittakerModule gNegOne φ) := by
  obtain ⟨P, hdeg, hP⟩ := exists_poly_mem_laurentAnn hφ
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hdeg
  let r₀ : GeZeroDeg := ⟨0, le_rfl⟩
  refine isReducible_of_whittakerVector_mode_poly gNegOne φ isCompl_gGeZeroSubmodule_gNegOne
    gGeZeroBasis gNegOneBasis r₀ P.natDegree hdeg (fun j ↦ P.coeff j)
    (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) ?_
  rintro ⟨y, hy⟩
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨k, rfl⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
    let xk : gNegOne := ⟨D (-1) (by omega) k, D_negOne_mem_gNegOne k⟩
    have hcoeff_eq : φ.apply xk = gNegOneModeFun φ (LaurentPolynomial.T k) :=
      (gNegOneModeFun_T φ k).symm
    have h0_term :
        (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gNegOneModeFun φ (LaurentPolynomial.T k))) •
          whittakerGen gNegOne φ = 0 := by
      have hact0 := whittakerGen_mem_whittakerSpace gNegOne φ xk
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact0
      rw [sub_smul (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k))
          (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gNegOneModeFun φ (LaurentPolynomial.T k))) (whittakerGen gNegOne φ),
        algebraMap_smul, ← hcoeff_eq, hact0, sub_self]
    rw [hcoeff_eq, ← sub_eq_zero,
      ← algebraMap_smul (UniversalEnvelopingAlgebra ℂ LoopWitt)
        (gNegOneModeFun φ (LaurentPolynomial.T k)),
      ← sub_smul (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k))
        (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gNegOneModeFun φ (LaurentPolynomial.T k))) _,
      Finset.smul_sum]
    have hterm_j : ∀ j ∈ Finset.range (P.natDegree + 1),
        (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gNegOneModeFun φ (LaurentPolynomial.T k))) •
          (P.coeff j •
            (UniversalEnvelopingAlgebra.ι ℂ ((gGeZeroBasis ⟨r₀, (j : ℤ)⟩ : LoopWitt)) •
              whittakerGen gNegOne φ)) =
          (P.coeff j * gNegOneModeFun φ (LaurentPolynomial.T (k + (j : ℤ)))) •
            whittakerGen gNegOne φ := by
      intro j _
      let xkj : gNegOne := ⟨D (-1) (by omega) (k + (j : ℤ)), D_negOne_mem_gNegOne (k + (j : ℤ))⟩
      have hact := whittakerGen_mem_whittakerSpace gNegOne φ xkj
      rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
      rw [smul_comm, ← mul_smul, coe_gGeZeroBasis, sub_algebraMap_mul_ι, add_smul, mul_smul]
      change P.coeff j •
        (UniversalEnvelopingAlgebra.ι ℂ (D 0 (by omega) (j : ℤ)) •
            ((UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
                (gNegOneModeFun φ (LaurentPolynomial.T k))) •
              whittakerGen gNegOne φ) +
          UniversalEnvelopingAlgebra.ι ℂ
            ⁅D (-1) (by omega) k, D 0 (by omega) (j : ℤ)⁆ • whittakerGen gNegOne φ) = _
      rw [h0_term, smul_zero, zero_add]
      simp only [lie_D, show (-1 : ℤ) ≤ -1 + 0 by omega, ↓reduceDIte]
      have hdeg0 : (0 - (-1 : ℤ)) = 1 := by omega
      have hDm1 : D (-1 + 0) (by omega) (k + (j : ℤ)) = D (-1) (by omega) (k + (j : ℤ)) := by
        congr 1
      rw [hdeg0, one_zsmul, hDm1, hact, gNegOneModeFun_T, smul_smul]
    rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_smul]
    have hsum0 :
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * gNegOneModeFun φ (LaurentPolynomial.T (k + (j : ℤ)))) = 0 := by
      have hP_toL : Polynomial.toLaurent P =
          ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • LaurentPolynomial.T (j : ℤ) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
          LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]
      have hact_P :
          (laurentAct (Polynomial.toLaurent P) (gNegOneModeFun φ)) (LaurentPolynomial.T k) = 0 := by
        rw [mem_laurentAnn_iff.mp hP, LinearMap.zero_apply]
      calc
        (∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * gNegOneModeFun φ (LaurentPolynomial.T (k + (j : ℤ)))) =
          (laurentAct (Polynomial.toLaurent P) (gNegOneModeFun φ)) (LaurentPolynomial.T k) := by
            rw [hP_toL]
            induction Finset.range (P.natDegree + 1) using Finset.induction_on with
            | empty => simp
            | insert j s hj ihs =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentAct_add, laurentAct_smul,
                LinearMap.add_apply, LinearMap.smul_apply, laurentAct_T_apply_T,
                smul_eq_mul, ihs]
        _ = 0 := hact_P
    rw [hsum0, zero_smul]
  | zero =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
    have hx0 : (⟨0, Submodule.zero_mem _⟩ : gNegOne) = 0 := rfl
    rw [hx0, φ.apply_zero]
    simp
  | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih₁ ih₂ ⊢
    have hxadd : (⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂⟩ : gNegOne) =
        ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
    rw [hxadd, φ.apply_add]
    change UniversalEnvelopingAlgebra.ι ℂ (y₁ + y₂) • _ =
      (φ.apply ⟨y₁, hy₁⟩ + φ.apply ⟨y₂, hy₂⟩) • _
    rw [map_add, add_smul, add_smul, ih₁, ih₂]
  | smul c y₁ hy₁ ih =>
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at ih ⊢
    have hxsmul : (⟨c • y₁, Submodule.smul_mem _ c hy₁⟩ : gNegOne) =
        c • ⟨y₁, hy₁⟩ := rfl
    rw [hxsmul, φ.apply_smul]
    change UniversalEnvelopingAlgebra.ι ℂ (c • y₁) • _ = (c • φ.apply ⟨y₁, hy₁⟩) • _
    rw [map_smul, smul_assoc, smul_assoc, ih]

/-! ### 3. PBW Weight, Mode Bounds, and Degree-`0` Action Helpers -/

/-- Degree-weighted size $\sum_{p} \alpha(p)(\deg(p) + 1)$ on PBW exponent vectors. -/
noncomputable def pbwWeight (α : PBWMode GeZeroDeg →₀ ℕ) : ℕ :=
  α.sum fun p n ↦ n * (p.deg.1.toNat + 1)

private def wordWeight (w : List (PBWMode GeZeroDeg)) : ℕ :=
  (w.map fun p ↦ p.deg.1.toNat + 1).sum

@[simp]
lemma pbwWeight_zero : pbwWeight 0 = 0 := by
  simp [pbwWeight]

@[simp]
lemma pbwWeight_single (p : PBWMode GeZeroDeg) (n : ℕ) :
    pbwWeight (Finsupp.single p n) = n * (p.deg.1.toNat + 1) := by
  classical
  simp [pbwWeight, Finsupp.sum_single_index]

lemma pbwWeight_add (α β : PBWMode GeZeroDeg →₀ ℕ) :
    pbwWeight (α + β) = pbwWeight α + pbwWeight β := by
  classical
  simp only [pbwWeight]
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro p n₁ n₂; ring

lemma pbwWeight_eq_zero_iff {α : PBWMode GeZeroDeg →₀ ℕ} :
    pbwWeight α = 0 ↔ α = 0 := by
  classical
  constructor
  · intro h
    ext p
    by_contra hp
    have hpos : 0 < α p * (p.deg.1.toNat + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hp) (by omega)
    have hle : α p * (p.deg.1.toNat + 1) ≤ pbwWeight α :=
      Finset.single_le_sum (f := fun q ↦ α q * (q.deg.1.toNat + 1)) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hp)
    omega
  · rintro rfl; exact pbwWeight_zero

private lemma wordWeight_cons (p : PBWMode GeZeroDeg) (w : List (PBWMode GeZeroDeg)) :
    wordWeight (p :: w) = p.deg.1.toNat + 1 + wordWeight w := by
  simp [wordWeight]

private lemma wordWeight_toFinsupp (w : List (PBWMode GeZeroDeg)) :
    pbwWeight (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) = wordWeight w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordWeight]
  | cons p ws ih =>
    have hms : ((p :: ws : List (PBWMode GeZeroDeg)) : Multiset (PBWMode GeZeroDeg)) =
        {p} + (ws : Multiset (PBWMode GeZeroDeg)) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, pbwWeight_add, pbwWeight_single,
      one_mul, ih, wordWeight_cons]

private lemma wordWeight_sort (α : PBWMode GeZeroDeg →₀ ℕ) :
    wordWeight (α.toMultiset.sort (· ≤ ·)) = pbwWeight α := by
  rw [← wordWeight_toFinsupp]
  congr 1
  rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

private noncomputable def pbwModeAbsSum (α : PBWMode GeZeroDeg →₀ ℕ) : ℤ :=
  α.sum fun p n ↦ (n : ℤ) * |p.mode|

private def wordModeAbsSum (w : List (PBWMode GeZeroDeg)) : ℤ :=
  (w.map fun p ↦ |p.mode|).sum

private lemma pbwModeAbsSum_zero : pbwModeAbsSum 0 = 0 := by
  simp [pbwModeAbsSum]

private lemma pbwModeAbsSum_single (p : PBWMode GeZeroDeg) (n : ℕ) :
    pbwModeAbsSum (Finsupp.single p n) = (n : ℤ) * |p.mode| := by
  classical
  simp [pbwModeAbsSum, Finsupp.sum_single_index]

private lemma pbwModeAbsSum_add (α β : PBWMode GeZeroDeg →₀ ℕ) :
    pbwModeAbsSum (α + β) = pbwModeAbsSum α + pbwModeAbsSum β := by
  classical
  simp only [pbwModeAbsSum]
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro p n₁ n₂; push_cast; ring

private lemma wordModeAbsSum_toFinsupp (w : List (PBWMode GeZeroDeg)) :
    pbwModeAbsSum (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) = wordModeAbsSum w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, wordModeAbsSum, pbwModeAbsSum_zero]
  | cons p ws ih =>
    have hms : ((p :: ws : List (PBWMode GeZeroDeg)) : Multiset (PBWMode GeZeroDeg)) =
        {p} + (ws : Multiset (PBWMode GeZeroDeg)) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, pbwModeAbsSum_add, pbwModeAbsSum_single,
      Nat.cast_one, one_mul, ih]
    rfl

private lemma wordModeAbsSum_sort (α : PBWMode GeZeroDeg →₀ ℕ) :
    wordModeAbsSum (α.toMultiset.sort (· ≤ ·)) = pbwModeAbsSum α := by
  rw [← wordModeAbsSum_toFinsupp]
  congr 1
  rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

private lemma sum_abs_mode_eq_pbwModeAbsSum_sub {μ : PBWMode GeZeroDeg →₀ ℕ}
    {s₁ s₂ : List (PBWMode GeZeroDeg)} {q : PBWMode GeZeroDeg}
    (hs : μ.toMultiset.sort (· ≤ ·) = s₁ ++ q :: s₂) :
    (s₁.map fun p ↦ |p.mode|).sum + (s₂.map fun p ↦ |p.mode|).sum =
      pbwModeAbsSum μ - |q.mode| := by
  have htot := wordModeAbsSum_sort μ
  rw [hs, wordModeAbsSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at htot
  omega

private lemma lth_le_length_of_mem_support (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) {δ : PBWMode GeZeroDeg →₀ ℕ}
    (hδ : δ ∈ ((gNegOnePBWBasis φ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
        whittakerGen gNegOne φ)).support) :
    lth δ ≤ w.length := by
  let B := gNegOnePBWBasis φ
  obtain ⟨err, herr_mem, hsort_eq⟩ :=
    pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt gNegOne φ
      isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis w
  rw [hsort_eq] at hδ
  have hB_eq : pbwBasisVec gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis =
      gNegOnePBWBasis φ := rfl
  rw [hB_eq, map_add (gNegOnePBWBasis φ).repr, (gNegOnePBWBasis φ).repr_self] at hδ
  rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
  · have hδ_eq : δ = Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg)) := by
      have h1' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      ext p
      have hp := DFunLike.congr_fun h1' p
      simp only [Multiset.toFinsupp_apply] at hp ⊢
      convert hp
    rw [hδ_eq, lth_def, ← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset,
      Multiset.coe_card]
  · exact le_of_lt (by
      by_contra hnot
      have h0 : (B.repr err) δ = 0 := by
        refine pbwSpanLt_induction gNegOne φ isCompl_gGeZeroSubmodule_gNegOne
          gGeZeroBasis gNegOneBasis (p := fun v ↦ (B.repr v) δ = 0) ?_
          (by simp)
          (fun v₁ v₂ hv₁ hv₂ ↦ by rw [map_add, Finsupp.add_apply, hv₁, hv₂, add_zero])
          (fun s v hv ↦ by rw [map_smul, Finsupp.smul_apply, hv, smul_zero])
          herr_mem
        intro β hβ
        change (B.repr (B β)) δ = 0
        rw [B.repr_self, Finsupp.single_apply]
        have hne : β ≠ δ := fun h ↦ by subst h; omega
        simp [hne]
      exact Finsupp.mem_support_iff.mp h2 h0)

private lemma lth_lt_length_of_mem_support_ne (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) {δ : PBWMode GeZeroDeg →₀ ℕ}
    (hδ : δ ∈ ((gNegOnePBWBasis φ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
        whittakerGen gNegOne φ)).support)
    (hne_w : δ ≠ Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) :
    lth δ < w.length := by
  let B := gNegOnePBWBasis φ
  obtain ⟨err, herr_mem, hsort_eq⟩ :=
    pbwMonomial_smul_eq_pbwBasisVec_add_pbwSpanLt gNegOne φ
      isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis w
  rw [hsort_eq] at hδ
  have hB_eq : pbwBasisVec gNegOne φ isCompl_gGeZeroSubmodule_gNegOne gGeZeroBasis gNegOneBasis =
      gNegOnePBWBasis φ := rfl
  rw [hB_eq, map_add (gNegOnePBWBasis φ).repr, (gNegOnePBWBasis φ).repr_self] at hδ
  rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
  · exfalso; apply hne_w
    have h1' := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    ext p
    have hp := DFunLike.congr_fun h1' p
    simp only [Multiset.toFinsupp_apply] at hp ⊢
    convert hp
  · by_contra hnot
    have h0 : (B.repr err) δ = 0 := by
      refine pbwSpanLt_induction gNegOne φ isCompl_gGeZeroSubmodule_gNegOne
        gGeZeroBasis gNegOneBasis (p := fun v ↦ (B.repr v) δ = 0) ?_
        (by simp)
        (fun v₁ v₂ hv₁ hv₂ ↦ by rw [map_add, Finsupp.add_apply, hv₁, hv₂, add_zero])
        (fun s v hv ↦ by rw [map_smul, Finsupp.smul_apply, hv, smul_zero])
        herr_mem
      intro β hβ
      change (B.repr (B β)) δ = 0
      rw [B.repr_self, Finsupp.single_apply]
      have hne : β ≠ δ := fun h ↦ by subst h; omega
      simp [hne]
    exact Finsupp.mem_support_iff.mp h2 h0

private lemma mem_support_finset_sum {ι α M : Type*} [AddCommMonoid M]
    {s : Finset ι} {F : ι → α →₀ M} {x : α} (hx : x ∈ (∑ i ∈ s, F i).support) :
    ∃ i ∈ s, x ∈ (F i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hxi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem his, hxi⟩

private def zeroCount (w : List (PBWMode GeZeroDeg)) : ℕ :=
  (w.filter (fun p ↦ decide (p.deg.1 = 0))).length

private lemma zeroCount_cons (p : PBWMode GeZeroDeg) (w : List (PBWMode GeZeroDeg)) :
    zeroCount (p :: w) = (if p.deg.1 = 0 then 1 else 0) + zeroCount w := by
  simp only [zeroCount, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp [Nat.add_comm]

private lemma lthAt_zero_toFinsupp (w : List (PBWMode GeZeroDeg)) :
    lthAt (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) ⟨0, le_rfl⟩ = zeroCount w := by
  induction w with
  | nil => simp [Multiset.toFinsupp_zero, zeroCount]
  | cons p ws ih =>
    have hms : ((p :: ws : List (PBWMode GeZeroDeg)) : Multiset (PBWMode GeZeroDeg)) =
        {p} + (ws : Multiset (PBWMode GeZeroDeg)) := rfl
    rw [hms, map_add, Multiset.toFinsupp_singleton, lthAt_add, lthAt_single, ih, zeroCount_cons]
    have hiff : p.deg = ⟨0, le_rfl⟩ ↔ p.deg.1 = 0 := Subtype.ext_iff
    by_cases hp : p.deg.1 = 0
    · have hp' : p.deg = ⟨0, le_rfl⟩ := hiff.mpr hp
      simp [hp']
    · have hp' : p.deg ≠ ⟨0, le_rfl⟩ := fun h ↦ hp (hiff.mp h)
      simp [hp, hp']

private lemma lthAt_zero_sort (α : PBWMode GeZeroDeg →₀ ℕ) :
    zeroCount (α.toMultiset.sort (· ≤ ·)) = lthAt α ⟨0, le_rfl⟩ := by
  rw [← lthAt_zero_toFinsupp]
  congr 1
  rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]

private lemma mem_modeSetAt_iff {α : PBWMode GeZeroDeg →₀ ℕ} {r : GeZeroDeg} {m : ℤ} :
    m ∈ modeSetAt α r ↔ ⟨r, m⟩ ∈ α.support := by
  classical
  simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hdeg⟩, rfl⟩
    cases p; dsimp at hdeg; subst hdeg; exact hp
  · intro hm
    exact ⟨⟨r, m⟩, ⟨hm, rfl⟩, rfl⟩

private lemma modeSetAt_zero_toFinsupp_subset (w : List (PBWMode GeZeroDeg)) :
    ∀ m ∈ modeSetAt (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) ⟨0, le_rfl⟩,
      ∃ p ∈ w, p.deg.1 = 0 ∧ p.mode = m := by
  intro m hm
  rw [mem_modeSetAt_iff, Finsupp.mem_support_iff, Multiset.toFinsupp_apply] at hm
  have hmem := Multiset.mem_coe.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hm))
  exact ⟨⟨⟨0, le_rfl⟩, m⟩, hmem, rfl, rfl⟩

private def HasMarkedMode (k B : ℤ) (w : List (PBWMode GeZeroDeg)) : Prop :=
  ∃ (u₁ u₂ : List (PBWMode GeZeroDeg)) (p₀ : PBWMode GeZeroDeg) (w₀ : ℤ),
    w = u₁ ++ p₀ :: u₂ ∧ p₀.mode = k + w₀ ∧
      |w₀| + (u₁.map fun p ↦ |p.mode|).sum + (u₂.map fun p ↦ |p.mode|).sum ≤ B

private def SortProp (φ : WhittakerFunction gNegOne) (w : List (PBWMode GeZeroDeg)) : Prop :=
  ∀ γ ∈ ((gNegOnePBWBasis φ).repr
    (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
      whittakerGen gNegOne φ)).support,
    pbwWeight γ ≤ wordWeight w ∧
      pbwModeAbsSum γ ≤ wordModeAbsSum w ∧
      (∀ k B : ℤ, HasMarkedMode k B w →
        ∃ m ∈ modeSet γ, |m - k| + (pbwModeAbsSum γ - |m|) ≤ B) ∧
      lthAt γ ⟨0, le_rfl⟩ ≤ zeroCount w ∧
      ((∀ p ∈ w, p.deg.1 = 0) →
        zeroCount w ≤ lthAt γ ⟨0, le_rfl⟩ ∧
          ∀ m ∈ modeSetAt γ ⟨0, le_rfl⟩, ∃ p ∈ w, p.deg.1 = 0 ∧ p.mode = m)

private lemma sortProp_of_pairwise (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) (hp : w.Pairwise (· ≤ ·)) :
    SortProp φ w := by
  intro γ hγ
  have heq :
      pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w •
        whittakerGen gNegOne φ =
        gNegOnePBWBasis φ (Multiset.toFinsupp (w : Multiset (PBWMode GeZeroDeg))) := by
    rw [gNegOnePBWBasis_apply, Multiset.toFinsupp_toMultiset, Multiset.coe_sort,
      List.mergeSort_eq_self (· ≤ ·) hp]
  rw [heq, (gNegOnePBWBasis φ).repr_self] at hγ
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)]
  refine ⟨le_of_eq (wordWeight_toFinsupp w), le_of_eq (wordModeAbsSum_toFinsupp w),
    fun k Bnd hm ↦ ?_, le_of_eq (lthAt_zero_toFinsupp w),
    fun _ ↦ ⟨ge_of_eq (lthAt_zero_toFinsupp w), modeSetAt_zero_toFinsupp_subset w⟩⟩
  rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
  have hp_mem : p₀ ∈ w := by rw [heq_list]; simp
  have htot := wordModeAbsSum_toFinsupp w
  rw [heq_list] at htot
  simp only [wordModeAbsSum, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at htot
  rw [← heq_list] at htot
  refine ⟨p₀.mode, mem_modeSet_iff.mpr ⟨p₀.deg, ?_⟩, ?_⟩
  · rw [Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
    exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hp_mem))
  · have : p₀.mode - k = w₀ := by omega
    rw [this, htot]; omega

private noncomputable def consMeasure (x : PBWMode GeZeroDeg)
    (l : List (PBWMode GeZeroDeg)) : ℕ :=
  l.length * (l.length + 2) + (l.filter (fun b ↦ decide (b < x))).length

private lemma filter_lt_length_le (x : PBWMode GeZeroDeg) (l : List (PBWMode GeZeroDeg)) :
    (l.filter (fun b ↦ decide (b < x))).length ≤ l.length :=
  List.length_filter_le _ _

private lemma filter_lt_of_lt_length_le {x y : PBWMode GeZeroDeg} (hyx : y < x) :
    ∀ (l : List (PBWMode GeZeroDeg)),
      (l.filter (fun b ↦ decide (b < y))).length ≤
        (l.filter (fun b ↦ decide (b < x))).length
  | [] => le_rfl
  | a :: as => by
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with hay hax hax
    · exact Nat.succ_le_succ (filter_lt_of_lt_length_le hyx as)
    · exact absurd (lt_trans hay hyx) hax
    · exact le_trans (filter_lt_of_lt_length_le hyx as) (Nat.le_succ _)
    · exact filter_lt_of_lt_length_le hyx as

private lemma cons_sort_support_invariant (φ : WhittakerFunction gNegOne) :
    ∀ (M : ℕ) (x : PBWMode GeZeroDeg) (l : List (PBWMode GeZeroDeg)),
      l.Pairwise (· ≤ ·) → consMeasure x l ≤ M → SortProp φ (x :: l) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro x l hl hmeas
    cases l with
    | nil => exact sortProp_of_pairwise φ [x] (List.pairwise_singleton _ _)
    | cons y ys =>
      by_cases hxy : x ≤ y
      · refine sortProp_of_pairwise φ (x :: y :: ys) ?_
        rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, hl⟩
        rcases List.mem_cons.mp hz with rfl | hzys
        · exact hxy
        · exact le_trans hxy ((List.pairwise_cons.mp hl).1 z hzys)
      · have hyx : y < x := lt_of_not_ge hxy
        have hys_pair : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl).2
        have hm_xs : consMeasure x ys < M := by
          have h1 := filter_lt_length_le x ys
          have h2 : (y :: ys).length = ys.length + 1 := rfl
          dsimp only [consMeasure] at hmeas ⊢
          rw [h2] at hmeas
          nlinarith
        have hxs_inv := ih (consMeasure x ys) hm_xs x ys hys_pair le_rfl
        let z : PBWMode GeZeroDeg :=
          ⟨⟨x.deg.1 + y.deg.1, by have := x.deg.2; have := y.deg.2; omega⟩, x.mode + y.mode⟩
        have hm_zs : consMeasure z ys < M := by
          have h1 := filter_lt_length_le z ys
          have h2 : (y :: ys).length = ys.length + 1 := rfl
          dsimp only [consMeasure] at hmeas ⊢
          rw [h2] at hmeas
          nlinarith
        have hzs_inv := ih (consMeasure z ys) hm_zs z ys hys_pair le_rfl
        let B := gNegOnePBWBasis φ
        have hbr :
            ⁅(gGeZeroBasis x : LoopWitt), (gGeZeroBasis y : LoopWitt)⁆ =
              ((y.deg.1 - x.deg.1 : ℤ) : ℂ) • (gGeZeroBasis z : LoopWitt) := by
          rw [coe_gGeZeroBasis, coe_gGeZeroBasis, coe_gGeZeroBasis, lie_D]
          have hdeg_ge : -1 ≤ x.deg.1 + y.deg.1 := by
            have := x.deg.2; have := y.deg.2; omega
          simp only [hdeg_ge, ↓reduceDIte, Int.cast_smul_eq_zsmul]
          rfl
        have hcomm_mon :
            pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (x :: y :: ys) •
              whittakerGen gNegOne φ =
            UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (x :: ys) •
                whittakerGen gNegOne φ) +
            ((y.deg.1 - x.deg.1 : ℤ) : ℂ) •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (z :: ys) •
                whittakerGen gNegOne φ) := by
          simp only [pbwMonomial_cons]
          have hlie :
              UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) *
                  UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) =
                UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) *
                    UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) +
                  UniversalEnvelopingAlgebra.ι ℂ
                    ⁅(gGeZeroBasis x : LoopWitt), (gGeZeroBasis y : LoopWitt)⁆ := by
            simpa using sub_algebraMap_mul_ι
              (gGeZeroBasis x : LoopWitt) (gGeZeroBasis y : LoopWitt) 0
          rw [← mul_smul, ← mul_assoc, hlie, hbr, map_smul, add_mul, add_smul,
            mul_smul, mul_smul, smul_mul_assoc, smul_assoc]
          congr 1
          rw [← mul_smul, ← mul_smul, ← mul_assoc]
        intro γ hγ
        rw [hcomm_mon, map_add B.repr, map_smul B.repr ((y.deg.1 - x.deg.1 : ℤ) : ℂ)] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_add hγ) with hγ₁ | hγ₂
        · have hrec :
              pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) (x :: ys) •
                whittakerGen gNegOne φ =
                ∑ μ ∈ (B.repr (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
                  (x :: ys) • whittakerGen gNegOne φ)).support,
                  (B.repr (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
                    (x :: ys) • whittakerGen gNegOne φ) μ) • B μ := by
            conv_lhs =>
              rw [← B.linearCombination_repr
                (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
                  (x :: ys) • whittakerGen gNegOne φ),
                Finsupp.linearCombination_apply]
            rfl
          rw [hrec, Finset.smul_sum, map_sum B.repr] at hγ₁
          obtain ⟨μ, hμ, hγ_μ⟩ := mem_support_finset_sum hγ₁
          rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt)),
            map_smul B.repr] at hγ_μ
          have hγ_μ' : γ ∈ (B.repr (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) •
              B μ)).support := Finsupp.support_smul hγ_μ
          have hμ_inv := hxs_inv μ hμ
          let l' := μ.toMultiset.sort (· ≤ ·)
          have hprod_y :
              UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y : LoopWitt) • B μ =
                pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
                  (y :: l') • whittakerGen gNegOne φ := by
            rw [gNegOnePBWBasis_apply, ← mul_smul, pbwMonomial_cons]
          rw [hprod_y] at hγ_μ'
          have hm_yl' : consMeasure y l' < M := by
            by_cases hμ_eq : μ = Multiset.toFinsupp ((x :: ys : List (PBWMode GeZeroDeg)) :
                Multiset (PBWMode GeZeroDeg))
            · have hperm : l'.Perm (x :: ys) := by
                dsimp only [l']
                rw [hμ_eq, Multiset.toFinsupp_toMultiset]
                exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
              have hlen_eq : l'.length = (y :: ys).length := by
                rw [hperm.length_eq]; rfl
              have hfilt_eq :
                  (l'.filter (fun b ↦ decide (b < y))).length =
                    ((x :: ys).filter (fun b ↦ decide (b < y))).length :=
                (hperm.filter _).length_eq
              have hfilt_x :
                  ((x :: ys).filter (fun b ↦ decide (b < y))).length ≤
                    (ys.filter (fun b ↦ decide (b < x))).length := by
                have hnot_xy : ¬ (x < y) := lt_asymm hyx
                simp only [List.filter_cons, decide_eq_true_eq, hnot_xy, ↓reduceIte]
                exact filter_lt_of_lt_length_le hyx ys
              have hfilt_yys :
                  ((y :: ys).filter (fun b ↦ decide (b < x))).length =
                    1 + (ys.filter (fun b ↦ decide (b < x))).length := by
                simp only [List.filter_cons, decide_eq_true_eq, hyx, ↓reduceIte, List.length_cons]
                omega
              dsimp only [consMeasure] at hmeas ⊢
              rw [hlen_eq]
              omega
            · have hlth_lt := lth_lt_length_of_mem_support_ne φ (x :: ys) hμ hμ_eq
              rw [lth_def] at hlth_lt
              have hl'_lt : l'.length < (y :: ys).length := by
                rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
                simp only [List.length_cons] at hlth_lt ⊢
                omega
              have h1 := filter_lt_length_le y l'
              have h2 := filter_lt_length_le x (y :: ys)
              dsimp only [consMeasure] at hmeas ⊢
              nlinarith
          have hstep_y := ih (consMeasure y l') hm_yl' y l' (Multiset.pairwise_sort _ _)
            le_rfl γ hγ_μ'
          refine ⟨?_, ?_, fun k Bnd hm ↦ ?_, ?_, fun h0pair ↦ ?_⟩
          · calc
              pbwWeight γ ≤ wordWeight (y :: l') := hstep_y.1
              _ = y.deg.1.toNat + 1 + pbwWeight μ := by rw [wordWeight_cons, wordWeight_sort]
              _ ≤ y.deg.1.toNat + 1 + wordWeight (x :: ys) := Nat.add_le_add_left hμ_inv.1 _
              _ = wordWeight (x :: y :: ys) := by simp [wordWeight]; ring
          · calc
              pbwModeAbsSum γ ≤ wordModeAbsSum (y :: l') := hstep_y.2.1
              _ = |y.mode| + pbwModeAbsSum μ := by
                    rw [wordModeAbsSum, List.map_cons, List.sum_cons, ← wordModeAbsSum,
                      wordModeAbsSum_sort]
              _ ≤ |y.mode| + wordModeAbsSum (x :: ys) :=
                    add_le_add_right hμ_inv.2.1 |y.mode|
              _ = wordModeAbsSum (x :: y :: ys) := by simp [wordModeAbsSum]; ring
          · apply hstep_y.2.2.1 k Bnd
            rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
            cases u₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq_list
              obtain ⟨hx_eq, rfl⟩ := heq_list
              simp only [List.map_nil, List.sum_nil, add_zero, List.map_cons,
                List.sum_cons] at hsum
              obtain ⟨m, hm_mem, hm_abs⟩ := hμ_inv.2.2.1 k (Bnd - |y.mode|)
                ⟨[], ys, p₀, w₀, by rw [hx_eq]; rfl, hmode, by simp; omega⟩
              obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm_mem
              have hmem_sort : ⟨r, m⟩ ∈ l' := by
                rw [Multiset.mem_sort, Finsupp.mem_toMultiset]; exact hr
              obtain ⟨s₁, s₂, hs_eq⟩ := List.append_of_mem hmem_sort
              have hs_sum := sum_abs_mode_eq_pbwModeAbsSum_sub hs_eq
              dsimp only at hs_sum
              refine ⟨y :: s₁, s₂, ⟨r, m⟩, m - k, ?_, by dsimp; ring, ?_⟩
              · rw [hs_eq]; rfl
              · simp only [List.map_cons, List.sum_cons]; omega
            | cons a u₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq_list
              obtain ⟨ha_eq, heq_rest⟩ := heq_list
              rw [← ha_eq] at hsum
              simp only [List.map_cons, List.sum_cons] at hsum
              cases u₁' with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at heq_rest
                obtain ⟨hy_eq, rfl⟩ := heq_rest
                simp only [List.map_nil, List.sum_nil, add_zero] at hsum
                have hsort_sum : (l'.map fun p ↦ |p.mode|).sum = pbwModeAbsSum μ := by
                  rw [← wordModeAbsSum, wordModeAbsSum_sort]
                have hμ_abs : pbwModeAbsSum μ ≤ |x.mode| + (ys.map fun p ↦ |p.mode|).sum :=
                  hμ_inv.2.1
                refine ⟨[], l', y, w₀, rfl, by rw [hy_eq]; exact hmode, ?_⟩
                simp only [List.map_nil, List.sum_nil, add_zero]; omega
              | cons b u₁'' =>
                simp only [List.cons_append, List.cons.injEq] at heq_rest
                obtain ⟨hb_eq, heq_ys⟩ := heq_rest
                rw [← hb_eq] at hsum
                simp only [List.map_cons, List.sum_cons] at hsum
                obtain ⟨m, hm_mem, hm_abs⟩ := hμ_inv.2.2.1 k (Bnd - |y.mode|)
                  ⟨x :: u₁'', u₂, p₀, w₀, by rw [heq_ys]; rfl, hmode,
                    by simp only [List.map_cons, List.sum_cons]; omega⟩
                obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm_mem
                have hmem_sort : ⟨r, m⟩ ∈ l' := by
                  rw [Multiset.mem_sort, Finsupp.mem_toMultiset]; exact hr
                obtain ⟨s₁, s₂, hs_eq⟩ := List.append_of_mem hmem_sort
                have hs_sum := sum_abs_mode_eq_pbwModeAbsSum_sub hs_eq
                dsimp only at hs_sum
                refine ⟨y :: s₁, s₂, ⟨r, m⟩, m - k, ?_, by dsimp; ring, ?_⟩
                · rw [hs_eq]; rfl
                · simp only [List.map_cons, List.sum_cons]; omega
          · calc
              lthAt γ ⟨0, le_rfl⟩ ≤ zeroCount (y :: l') := hstep_y.2.2.2.1
              _ = (if y.deg.1 = 0 then 1 else 0) + lthAt μ ⟨0, le_rfl⟩ := by
                    rw [zeroCount_cons, lthAt_zero_sort]
              _ ≤ (if y.deg.1 = 0 then 1 else 0) + zeroCount (x :: ys) :=
                    Nat.add_le_add_left hμ_inv.2.2.2.1 _
              _ = zeroCount (x :: y :: ys) := by simp [zeroCount_cons]; ring
          · have hx0 : x.deg.1 = 0 := h0pair x (List.mem_cons_self ..)
            have hy0 : y.deg.1 = 0 := h0pair y (List.mem_cons_of_mem x (List.mem_cons_self ..))
            have hall0_xs : ∀ p ∈ x :: ys, p.deg.1 = 0 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hpys
              · exact hx0
              · exact h0pair p (List.mem_cons_of_mem x (List.mem_cons_of_mem y hpys))
            obtain ⟨hμ_zge, hμ_zmode⟩ := hμ_inv.2.2.2.2 hall0_xs
            have hzero_xs : zeroCount (x :: ys) = (x :: ys).length := by
              simp only [zeroCount_cons, hx0, ↓reduceIte, List.length_cons]
              have hfilt : ys.filter (fun p ↦ decide (p.deg.1 = 0)) = ys :=
                List.filter_eq_self.mpr fun p hp ↦
                  decide_eq_true (hall0_xs p (List.mem_cons_of_mem x hp))
              simp only [zeroCount, hfilt]; omega
            have hl'_zero : ∀ q ∈ l', q.deg.1 = 0 := by
              intro q hq
              have hq_supp : q ∈ μ.support := by
                rw [← Finsupp.mem_toMultiset, ← Multiset.mem_sort (· ≤ ·)]; exact hq
              by_contra hq_ne0
              have hq_pos : 1 ≤ q.deg.1.toNat := by have := q.deg.2; omega
              have hwt_gt : lth μ < pbwWeight μ := by
                classical
                simp only [lth_def, Finsupp.degree, pbwWeight, Finsupp.sum]
                refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨q, hq_supp, ?_⟩
                · exact Nat.le_mul_of_pos_right _ (by omega)
                · have hμq_pos : 0 < μ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_supp)
                  nlinarith
              have hwt_le : pbwWeight μ ≤ (x :: ys).length := by
                have h1 := hμ_inv.1
                have h2 : wordWeight (x :: ys) = (x :: ys).length := by
                  simp only [wordWeight, List.map_cons, List.sum_cons, hx0]
                  have hmap : ys.map (fun p : PBWMode GeZeroDeg ↦ p.deg.1.toNat + 1) =
                      List.replicate ys.length 1 := by
                    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
                    have hi_ys : i < ys.length := by simpa using hi1
                    simp only [List.getElem_map, List.getElem_replicate]
                    simp [hall0_xs (ys[i]) (List.mem_cons_of_mem x (List.getElem_mem _))]
                  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
                  simp only [List.length_cons]
                  omega
                omega
              have hle_lth : lthAt μ ⟨0, le_rfl⟩ ≤ lth μ := by
                classical
                simp only [lthAt_def, lth_def, Finsupp.sum, Finsupp.degree]
                exact Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega
              omega
            have hall0_yl' : ∀ p ∈ y :: l', p.deg.1 = 0 := fun p hp ↦ by
              rcases List.mem_cons.mp hp with rfl | hql'
              · exact hy0
              · exact hl'_zero p hql'
            obtain ⟨hγ_zge, hγ_zmode⟩ := hstep_y.2.2.2.2 hall0_yl'
            refine ⟨?_, fun m hm ↦ ?_⟩
            · calc
                zeroCount (x :: y :: ys) =
                    (if y.deg.1 = 0 then 1 else 0) + zeroCount (x :: ys) := by
                  simp [zeroCount_cons]; ring
                _ ≤ (if y.deg.1 = 0 then 1 else 0) + lthAt μ ⟨0, le_rfl⟩ :=
                  Nat.add_le_add_left hμ_zge _
                _ = zeroCount (y :: l') := by rw [zeroCount_cons, lthAt_zero_sort]
                _ ≤ lthAt γ ⟨0, le_rfl⟩ := hγ_zge
            · obtain ⟨q, hq_mem, hq0, rfl⟩ := hγ_zmode m hm
              rcases List.mem_cons.mp hq_mem with rfl | hql'
              · exact ⟨q, List.mem_cons_of_mem x (List.mem_cons_self ..), hq0, rfl⟩
              · have hq_supp : q ∈ μ.support := by
                  rw [← Finsupp.mem_toMultiset, ← Multiset.mem_sort (· ≤ ·)]
                  exact hql'
                have hq_eq : q = ⟨⟨0, le_rfl⟩, q.mode⟩ := by
                  cases q with | mk d m =>
                  congr 1; exact Subtype.ext hq0
                obtain ⟨p, hp_mem, hp0, hpm⟩ :=
                  hμ_zmode q.mode (mem_modeSetAt_iff.mpr (hq_eq ▸ hq_supp))
                rcases List.mem_cons.mp hp_mem with rfl | hpys
                · exact ⟨p, List.mem_cons_self .., hp0, hpm⟩
                · exact ⟨p, List.mem_cons_of_mem x (List.mem_cons_of_mem y hpys), hp0, hpm⟩
        · have hγ₂' : γ ∈ (B.repr (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
              (z :: ys) • whittakerGen gNegOne φ)).support := Finsupp.support_smul hγ₂
          have hstep_z := hzs_inv γ hγ₂'
          refine ⟨?_, ?_, fun k Bnd hm ↦ ?_, ?_, fun hall0 ↦ ?_⟩
          · have hwt_z : wordWeight (z :: ys) ≤ wordWeight (x :: y :: ys) := by
              simp only [wordWeight, List.map_cons, List.sum_cons, z]
              have hx0 : 0 ≤ x.deg.1 := x.deg.2
              have hy0 : 0 ≤ y.deg.1 := y.deg.2
              have hnat : (x.deg.1 + y.deg.1).toNat = x.deg.1.toNat + y.deg.1.toNat :=
                Int.toNat_add hx0 hy0
              omega
            exact le_trans hstep_z.1 hwt_z
          · have habs_z : wordModeAbsSum (z :: ys) ≤ wordModeAbsSum (x :: y :: ys) := by
              simp only [wordModeAbsSum, List.map_cons, List.sum_cons, z]
              have htri : |x.mode + y.mode| ≤ |x.mode| + |y.mode| := abs_add_le x.mode y.mode
              omega
            exact le_trans hstep_z.2.1 habs_z
          · apply hstep_z.2.2.1 k Bnd
            rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
            cases u₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq_list
              obtain ⟨hx_eq, rfl⟩ := heq_list
              simp only [List.map_nil, List.sum_nil, add_zero, List.map_cons,
                List.sum_cons] at hsum
              refine ⟨[], ys, z, w₀ + y.mode, rfl, ?_, ?_⟩
              · dsimp [z]; rw [hx_eq, hmode]; ring
              · have htri : |w₀ + y.mode| ≤ |w₀| + |y.mode| := abs_add_le w₀ y.mode
                simp only [List.map_nil, List.sum_nil, add_zero]; omega
            | cons a u₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq_list
              obtain ⟨hx_eq, heq_rest⟩ := heq_list
              cases u₁' with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at heq_rest
                obtain ⟨hy_eq, rfl⟩ := heq_rest
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero] at hsum
                refine ⟨[], ys, z, a.mode + w₀, rfl, ?_, ?_⟩
                · dsimp [z]; rw [hx_eq, hy_eq, hmode]; ring
                · have htri : |a.mode + w₀| ≤ |a.mode| + |w₀| := abs_add_le a.mode w₀
                  simp only [List.map_nil, List.sum_nil, add_zero]; omega
              | cons b u₁'' =>
                simp only [List.cons_append, List.cons.injEq] at heq_rest
                obtain ⟨hb_eq, heq_ys⟩ := heq_rest
                rw [← hx_eq, ← hb_eq] at hsum
                simp only [List.map_cons, List.sum_cons] at hsum
                refine ⟨z :: u₁'', u₂, p₀, w₀, by rw [heq_ys]; rfl, hmode, ?_⟩
                have htri : |x.mode + y.mode| ≤ |x.mode| + |y.mode| := abs_add_le x.mode y.mode
                simp only [List.map_cons, List.sum_cons, z]; omega
          · have hz_zero_le : zeroCount (z :: ys) ≤ zeroCount (x :: y :: ys) := by
              have hx0 : 0 ≤ x.deg.1 := x.deg.2
              have hy0 : 0 ≤ y.deg.1 := y.deg.2
              simp only [zeroCount_cons, z]
              split_ifs <;> omega
            exact le_trans hstep_z.2.2.2.1 hz_zero_le
          · exfalso
            have hx0 : x.deg.1 = 0 := hall0 x (List.mem_cons_self ..)
            have hy0 : y.deg.1 = 0 := hall0 y (List.mem_cons_of_mem x (List.mem_cons_self ..))
            have hcoeff0 : ((y.deg.1 - x.deg.1 : ℤ) : ℂ) = 0 := by simp [hx0, hy0]
            rw [hcoeff0, zero_smul] at hγ₂
            simp at hγ₂

private lemma word_sort_support_invariant (φ : WhittakerFunction gNegOne)
    (w : List (PBWMode GeZeroDeg)) : SortProp φ w := by
  induction w with
  | nil => exact sortProp_of_pairwise φ [] List.Pairwise.nil
  | cons x xs ih =>
    by_cases hpair : (x :: xs).Pairwise (· ≤ ·)
    · exact sortProp_of_pairwise φ (x :: xs) hpair
    let B := gNegOnePBWBasis φ
    have hxs_expand :
        pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) xs •
          whittakerGen gNegOne φ =
          ∑ δ ∈ (B.repr (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) xs •
            whittakerGen gNegOne φ)).support,
            (B.repr (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) xs •
              whittakerGen gNegOne φ) δ) • B δ := by
      conv_lhs =>
        rw [← B.linearCombination_repr
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) xs •
            whittakerGen gNegOne φ),
          Finsupp.linearCombination_apply]
      rfl
    intro γ hγ
    rw [pbwMonomial_cons, mul_smul, hxs_expand, Finset.smul_sum, map_sum B.repr] at hγ
    obtain ⟨δ, hδ, hγ_δ⟩ := mem_support_finset_sum hγ
    rw [smul_comm (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt)),
      map_smul B.repr] at hγ_δ
    have hγ_δ' : γ ∈ (B.repr (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) •
        B δ)).support := Finsupp.support_smul hγ_δ
    have hδ_inv := ih δ hδ
    let l := δ.toMultiset.sort (· ≤ ·)
    have hprod_x :
        UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis x : LoopWitt) • B δ =
          pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
            (x :: l) • whittakerGen gNegOne φ := by
      rw [gNegOnePBWBasis_apply, ← mul_smul, pbwMonomial_cons]
    rw [hprod_x] at hγ_δ'
    have hstep_x := cons_sort_support_invariant φ (consMeasure x l) x l
      (Multiset.pairwise_sort _ _) le_rfl γ hγ_δ'
    refine ⟨?_, ?_, fun k Bnd hm ↦ ?_, ?_, fun hall0 ↦ ?_⟩
    · calc
        pbwWeight γ ≤ wordWeight (x :: l) := hstep_x.1
        _ = x.deg.1.toNat + 1 + pbwWeight δ := by rw [wordWeight_cons, wordWeight_sort]
        _ ≤ x.deg.1.toNat + 1 + wordWeight xs := Nat.add_le_add_left hδ_inv.1 _
        _ = wordWeight (x :: xs) := (wordWeight_cons x xs).symm
    · calc
        pbwModeAbsSum γ ≤ wordModeAbsSum (x :: l) := hstep_x.2.1
        _ = |x.mode| + pbwModeAbsSum δ := by
              rw [wordModeAbsSum, List.map_cons, List.sum_cons, ← wordModeAbsSum,
                wordModeAbsSum_sort]
        _ ≤ |x.mode| + wordModeAbsSum xs := add_le_add_right hδ_inv.2.1 |x.mode|
        _ = wordModeAbsSum (x :: xs) := by simp [wordModeAbsSum]
    · apply hstep_x.2.2.1 k Bnd
      rcases hm with ⟨u₁, u₂, p₀, w₀, heq_list, hmode, hsum⟩
      cases u₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq_list
        obtain ⟨hx_eq, rfl⟩ := heq_list
        simp only [List.map_nil, List.sum_nil, add_zero] at hsum
        refine ⟨[], l, p₀, w₀, by rw [hx_eq]; rfl, hmode, ?_⟩
        have hsum_sort : (l.map fun p ↦ |p.mode|).sum = pbwModeAbsSum δ := by
          rw [← wordModeAbsSum, wordModeAbsSum_sort]
        have hle_xs : pbwModeAbsSum δ ≤ (xs.map fun p ↦ |p.mode|).sum := hδ_inv.2.1
        simp only [List.map_nil, List.sum_nil, add_zero]; omega
      | cons a u₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq_list
        obtain ⟨ha_eq, heq_rest⟩ := heq_list
        rw [← ha_eq] at hsum
        simp only [List.map_cons, List.sum_cons] at hsum
        obtain ⟨m, hm_mem, hm_abs⟩ := hδ_inv.2.2.1 k (Bnd - |x.mode|)
          ⟨u₁', u₂, p₀, w₀, heq_rest, hmode, by omega⟩
        obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm_mem
        have hmem_sort : ⟨r, m⟩ ∈ l := by
          rw [Multiset.mem_sort, Finsupp.mem_toMultiset]; exact hr
        obtain ⟨s₁, s₂, hs_eq⟩ := List.append_of_mem hmem_sort
        have hs_sum := sum_abs_mode_eq_pbwModeAbsSum_sub hs_eq
        dsimp only at hs_sum
        refine ⟨x :: s₁, s₂, ⟨r, m⟩, m - k, ?_, by dsimp; ring, ?_⟩
        · rw [hs_eq]; rfl
        · simp only [List.map_cons, List.sum_cons]; omega
    · calc
        lthAt γ ⟨0, le_rfl⟩ ≤ zeroCount (x :: l) := hstep_x.2.2.2.1
        _ = (if x.deg.1 = 0 then 1 else 0) + lthAt δ ⟨0, le_rfl⟩ := by
              rw [zeroCount_cons, lthAt_zero_sort]
        _ ≤ (if x.deg.1 = 0 then 1 else 0) + zeroCount xs :=
              Nat.add_le_add_left hδ_inv.2.2.2.1 _
        _ = zeroCount (x :: xs) := (zeroCount_cons x xs).symm
    · have hx0 : x.deg.1 = 0 := hall0 x (List.mem_cons_self ..)
      have hall0_xs : ∀ p ∈ xs, p.deg.1 = 0 := fun p hp ↦ hall0 p (List.mem_cons_of_mem x hp)
      obtain ⟨hδ_zge, hδ_zmode⟩ := hδ_inv.2.2.2.2 hall0_xs
      have hzero_xs : zeroCount xs = xs.length := by
        have hfilt : xs.filter (fun p ↦ decide (p.deg.1 = 0)) = xs :=
          List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (hall0_xs p hp)
        simp only [zeroCount, hfilt]
      have hl_zero : ∀ q ∈ l, q.deg.1 = 0 := by
        intro q hq
        have hq_supp : q ∈ δ.support := by
          rw [← Finsupp.mem_toMultiset, ← Multiset.mem_sort (· ≤ ·)]; exact hq
        by_contra hq_ne0
        have hq_pos : 1 ≤ q.deg.1.toNat := by have := q.deg.2; omega
        have hwt_gt : lth δ < pbwWeight δ := by
          classical
          simp only [lth_def, Finsupp.degree, pbwWeight, Finsupp.sum]
          refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨q, hq_supp, ?_⟩
          · exact Nat.le_mul_of_pos_right _ (by omega)
          · have hδq_pos : 0 < δ q := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_supp)
            nlinarith
        have hwt_le : pbwWeight δ ≤ xs.length := by
          have h1 := hδ_inv.1
          have h2 : wordWeight xs = xs.length := by
            simp only [wordWeight]
            have hmap : xs.map (fun p : PBWMode GeZeroDeg ↦ p.deg.1.toNat + 1) =
                List.replicate xs.length 1 := by
              refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
              have hi_xs : i < xs.length := by simpa using hi1
              simp only [List.getElem_map, List.getElem_replicate]
              simp [hall0_xs (xs[i]) (List.getElem_mem _)]
            rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
          omega
        have hle_lth : lthAt δ ⟨0, le_rfl⟩ ≤ lth δ := by
          classical
          simp only [lthAt_def, lth_def, Finsupp.sum, Finsupp.degree]
          exact Finset.sum_le_sum fun p _ ↦ by split_ifs <;> omega
        omega
      have hall0_xl : ∀ p ∈ x :: l, p.deg.1 = 0 := fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hql
        · exact hx0
        · exact hl_zero p hql
      obtain ⟨hγ_zge, hγ_zmode⟩ := hstep_x.2.2.2.2 hall0_xl
      refine ⟨?_, fun m hm ↦ ?_⟩
      · calc
          zeroCount (x :: xs) = (if x.deg.1 = 0 then 1 else 0) + zeroCount xs := zeroCount_cons x xs
          _ ≤ (if x.deg.1 = 0 then 1 else 0) + lthAt δ ⟨0, le_rfl⟩ := Nat.add_le_add_left hδ_zge _
          _ = zeroCount (x :: l) := by rw [zeroCount_cons, lthAt_zero_sort]
          _ ≤ lthAt γ ⟨0, le_rfl⟩ := hγ_zge
      · obtain ⟨q, hq_mem, hq0, rfl⟩ := hγ_zmode m hm
        rcases List.mem_cons.mp hq_mem with rfl | hql
        · exact ⟨q, List.mem_cons_self .., hq0, rfl⟩
        · have hq_supp : q ∈ δ.support := by
            rw [← Finsupp.mem_toMultiset, ← Multiset.mem_sort (· ≤ ·)]
            exact hql
          have hq_eq : q = ⟨⟨0, le_rfl⟩, q.mode⟩ := by
            cases q with | mk d m =>
            congr 1; exact Subtype.ext hq0
          obtain ⟨p, hp_mem, hp0, hpm⟩ := hδ_zmode q.mode (mem_modeSetAt_iff.mpr (hq_eq ▸ hq_supp))
          exact ⟨p, List.mem_cons_of_mem x hp_mem, hp0, hpm⟩

end Papers.arxiv_2509_24574

