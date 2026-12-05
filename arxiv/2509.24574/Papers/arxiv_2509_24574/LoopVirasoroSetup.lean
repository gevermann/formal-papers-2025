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

public import Mathlib.Algebra.Lie.Loop
public import PaperLib.RepresentationTheory.VirasoroModule.Algebra
public import Papers.arxiv_2509_24574.Section3Setup

/-!
# Setup for Loop Virasoro Whittaker Modules (Section 5)

Uses the canonical `PaperLib` carrier `VirasoroAlgebra ℂ`
(`PaperLib.RepresentationTheory.VirasoroModule.Algebra`) and defines `LoopVirasoro =
VirasoroAlgebra ℂ ⊗ ℂ[t, t⁻¹]`, the Witt-to-Virasoro embeddings `wittToVirasoro` and
`loopWittToVirasoro`, the involutions `virInvolution` and `loopVirInvolution` of Remark 5.1, the
Whittaker pairs `(LoopVirasoro, LGe N)` and `(LoopVirasoro, LLeNeg N)` for `N ≥ 1`, their PBW
bases, and the induced mode functionals `LGeModeFun` and `LLeNegModeFun` from Section 5
(lines 1058–1150) of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`,

under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct LaurentPolynomial

/-! ### 1. Polymorphic Helpers and the Virasoro Lie Algebra `VirasoroAlgebra ℂ` -/

private lemma finset_sum_lie {L ι : Type*} [LieRing L] (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]

private lemma finset_lie_sum {L ι : Type*} [LieRing L] (x : L) (s : Finset ι) (f : ι → L) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]

private lemma basis_repr_sum {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (x : V) :
    x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  rfl

private lemma lieHom_map_lie_of_basis {L₁ L₂ ι : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (b : Module.Basis ι ℂ L₁) (f : L₁ →ₗ[ℂ] L₂)
    (hb : ∀ i j : ι, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) (x y : L₁) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  conv_lhs => rw [basis_repr_sum b x]
  conv_rhs => rw [basis_repr_sum b x]
  simp only [finset_sum_lie, smul_lie, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((b.repr x) i • ·) ?_
  conv_lhs => rw [basis_repr_sum b y]
  conv_rhs => rw [basis_repr_sum b y]
  simp only [finset_lie_sum, lie_smul, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg ((b.repr y) j • ·) (hb i j)

private lemma injective_of_basis_comp {V W ι κ : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (b₁ : Module.Basis ι ℂ V) (b₂ : Module.Basis κ ℂ W)
    (f : V →ₗ[ℂ] W) (e : ι → κ) (he : Function.Injective e) (hfb : ∀ i, f (b₁ i) = b₂ (e i)) :
    Function.Injective f := by
  classical
  rw [injective_iff_map_eq_zero]; intro x hx
  have hx' : ∑ i ∈ (b₁.repr x).support, b₁.repr x i • b₂ (e i) = 0 := by
    calc ∑ i ∈ (b₁.repr x).support, b₁.repr x i • b₂ (e i)
        = ∑ i ∈ (b₁.repr x).support, f (b₁.repr x i • b₁ i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hfb i]
      _ = f x := by rw [← map_sum, ← basis_repr_sum b₁ x]
      _ = 0 := hx
  apply b₁.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]
  by_cases hi : i ∈ (b₁.repr x).support
  · exact linearIndependent_iff'.mp (b₂.linearIndependent.comp e he) _ (b₁.repr x) hx' i hi
  · exact Finsupp.notMem_support_iff.mp hi

private lemma lie_span_mem_span {L : Type*} [LieRing L] [LieAlgebra ℂ L] (S T U : Set L)
    (hST : ∀ u ∈ S, ∀ v ∈ T, ⁅u, v⁆ ∈ Submodule.span ℂ U)
    {x y : L} (hx : x ∈ Submodule.span ℂ S) (hy : y ∈ Submodule.span ℂ T) :
    ⁅x, y⁆ ∈ Submodule.span ℂ U := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv => exact hST u hu v hv
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

private lemma lieEquiv_span_mem_subalgebra {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L →ₗ⁅ℂ⁆ L) (S : Set L) (a : LieSubalgebra ℂ L) (hS : ∀ u ∈ S, e u ∈ a)
    {x : L} (hx : x ∈ Submodule.span ℂ S) : e x ∈ a := by
  induction hx using Submodule.span_induction with
  | mem u hu => exact hS u hu
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact a.add_mem ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact a.smul_mem c ih

private noncomputable def loopLieHom {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) :
    LieAlgebra.loopAlgebra ℂ ℤ L₁ →ₗ⁅ℂ⁆ LieAlgebra.loopAlgebra ℂ ℤ L₂ where
  toLinearMap := LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) f.toLinearMap
  map_lie' {x y} := by
    let g := LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) f.toLinearMap
    change g ⁅x, y⁆ = ⁅g x, g y⁆
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      induction y using TensorProduct.inductionOn with
      | tmul b v =>
        simp only [g, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.lTensor_tmul,
          LieHom.coe_toLinearMap, LieHom.map_lie]
      | add _ _ ih₁ ih₂ => rw [lie_add, map_add, map_add, lie_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => rw [add_lie, map_add, map_add, add_lie, ih₁, ih₂]

/-- The generator $\mathrm{d}_n$ in `VirasoroAlgebra ℂ`. -/
noncomputable abbrev virDGen (n : ℤ) : VirasoroAlgebra ℂ := VirasoroAlgebra.gen ℂ n

/-- The central generator $\mathbf{c}$ in `VirasoroAlgebra ℂ`. -/
noncomputable abbrev virCGen : VirasoroAlgebra ℂ := VirasoroAlgebra.central ℂ

/-- Virasoro bracket in `VirasoroAlgebra ℂ`:
`⁅virDGen i, virDGen j⁆ = ((j - i : ℤ) : ℂ) • virDGen (i + j) +
  (if i + j = 0 then ((i^3 - i) / 12) else 0) • virCGen`. -/
theorem lie_virDGen (i j : ℤ) :
    ⁅virDGen i, virDGen j⁆ =
      ((j - i : ℤ) : ℂ) • virDGen (i + j) +
        (if i + j = 0 then (((i : ℂ) ^ 3 - (i : ℂ)) / 12) else 0) • virCGen := by
  rw [VirasoroAlgebra.lie_gen_gen, ite_smul, zero_smul]

theorem lie_virDGen_virCGen (n : ℤ) : ⁅virDGen n, virCGen⁆ = 0 :=
  VirasoroAlgebra.lie_central_right (virDGen n)
theorem lie_virCGen_virDGen (n : ℤ) : ⁅virCGen, virDGen n⁆ = 0 :=
  VirasoroAlgebra.lie_central_left (virDGen n)
theorem lie_virCGen_right (x : VirasoroAlgebra ℂ) : ⁅x, virCGen⁆ = 0 :=
  VirasoroAlgebra.lie_central_right x
theorem lie_virCGen_left (x : VirasoroAlgebra ℂ) : ⁅virCGen, x⁆ = 0 :=
  VirasoroAlgebra.lie_central_left x

/-- Canonical `ℂ`-basis of `VirasoroAlgebra ℂ` indexed by `Option ℤ`
(`none ↦ virCGen`, `some i ↦ virDGen i`). -/
noncomputable abbrev virBasis : Module.Basis (Option ℤ) ℂ (VirasoroAlgebra ℂ) :=
  VirasoroAlgebra.basis ℂ

theorem virBasis_none : virBasis none = virCGen := VirasoroAlgebra.basis_none

theorem virBasis_some (i : ℤ) : virBasis (some i) = virDGen i := VirasoroAlgebra.basis_some i

/-- Lie algebra embedding of the polynomial Witt algebra `wittSubalgebra` ($\mathcal{W}$) into
`VirasoroAlgebra ℂ` ($\mathrm{Vir}$) sending `wittGen n hn` to `virDGen n`. -/
noncomputable def wittToVirasoro : wittSubalgebra →ₗ⁅ℂ⁆ VirasoroAlgebra ℂ :=
  let f : wittSubalgebra →ₗ[ℂ] VirasoroAlgebra ℂ :=
    wittBasis.constr ℂ fun i : WittIndex ↦ virDGen i.1
  { toLinearMap := f
    map_lie' := fun {x y} ↦ lieHom_map_lie_of_basis wittBasis f (by
      rintro ⟨n, hn⟩ ⟨m, hm⟩
      have hfa : ∀ (k : ℤ) (hk : -1 ≤ k), f (wittGen k hk) = virDGen k := fun k hk ↦ by
        rw [← wittBasis_apply ⟨k, hk⟩]; exact Module.Basis.constr_basis wittBasis ℂ _ ⟨k, hk⟩
      rw [wittBasis_apply, wittBasis_apply]; dsimp only
      rw [hfa n hn, hfa m hm, lie_wittGen, lie_virDGen]
      split_ifs with hnm hnm0
      · rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, hfa (n + m) hnm]
        have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      · rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, hfa (n + m) hnm, zero_smul, add_zero]
      · exfalso; omega
      · have hmn : m - n = 0 := by omega
        rw [map_zero, hmn, Int.cast_zero, zero_smul, zero_smul, add_zero]) x y }

@[simp] theorem wittToVirasoro_apply (n : ℤ) (hn : -1 ≤ n) :
    wittToVirasoro (wittGen n hn) = virDGen n := by
  rw [← wittBasis_apply ⟨n, hn⟩]; exact Module.Basis.constr_basis wittBasis ℂ _ ⟨n, hn⟩

theorem wittToVirasoro_injective : Function.Injective wittToVirasoro :=
  injective_of_basis_comp wittBasis virBasis wittToVirasoro.toLinearMap
    (fun j : WittIndex ↦ some j.1) (fun _ _ h ↦ Subtype.ext (Option.some.inj h))
    fun i ↦ by
      change wittToVirasoro (wittBasis i) = _
      rw [wittBasis_apply, wittToVirasoro_apply, virBasis_some]

/-! ### 2. The Loop Virasoro Lie Algebra $\mathfrak{L} = Vir \otimes \mathcal{A}$ -/

/-- The loop Virasoro Lie algebra
$\mathfrak{L} = Vir \otimes_{\mathbb{C}} \mathbb{C}[t, t^{-1}]$. -/
abbrev LoopVirasoro := LieAlgebra.loopAlgebra ℂ ℤ (VirasoroAlgebra ℂ)

/-- Canonical `ℂ`-basis of `LoopVirasoro` indexed by `Option ℤ × ℤ`. -/
noncomputable def loopVirBasis : Module.Basis (Option ℤ × ℤ) ℂ LoopVirasoro :=
  ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct virBasis).reindex (Equiv.prodComm ℤ (Option ℤ))

/-- The basis element $\mathrm{D}(n, k) = \mathrm{d}_n \otimes t^k \in \mathfrak{L}$. -/
@[expose] noncomputable def virDLoop (n k : ℤ) : LoopVirasoro :=
  AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virDGen n
theorem virDLoop_def (n k : ℤ) :
    virDLoop n k = AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virDGen n := rfl

/-- The central loop element $\mathbf{c} \otimes t^k \in \mathfrak{L}$. -/
@[expose] noncomputable def virCLoop (k : ℤ) : LoopVirasoro :=
  AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virCGen
theorem virCLoop_def (k : ℤ) :
    virCLoop k = AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virCGen := rfl

/-- For $f \in \mathbb{C}[t, t^{-1}]$ and $n \in \mathbb{Z}$,
$\mathrm{D}(n, f) = \mathrm{d}_n \otimes f$. -/
@[expose] noncomputable def virDPoly (n : ℤ) (f : ℂ[T;T⁻¹]) : LoopVirasoro :=
  (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] virDGen n
theorem virDPoly_def (n : ℤ) (f : ℂ[T;T⁻¹]) :
    virDPoly n f = (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] virDGen n := rfl

/-- For $f \in \mathbb{C}[t, t^{-1}]$, the central polynomial element
$\mathbf{c} \otimes f \in \mathfrak{L}$. -/
@[expose] noncomputable def virCPoly (f : ℂ[T;T⁻¹]) : LoopVirasoro :=
  (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] virCGen
theorem virCPoly_def (f : ℂ[T;T⁻¹]) :
    virCPoly f = (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] virCGen := rfl

@[simp] theorem loopVirBasis_none (k : ℤ) : loopVirBasis (none, k) = virCLoop k := by
  rw [loopVirBasis, Module.Basis.reindex_apply]
  change ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct virBasis) (k, none) = virCLoop k
  rw [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, virBasis_none]; rfl

@[simp] theorem loopVirBasis_some (n k : ℤ) : loopVirBasis (some n, k) = virDLoop n k := by
  rw [loopVirBasis, Module.Basis.reindex_apply]
  change ((AddMonoidAlgebra.basis ℤ ℂ).tensorProduct virBasis) (k, some n) = virDLoop n k
  rw [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, virBasis_some]; rfl

@[simp] theorem virDPoly_T (n k : ℤ) : virDPoly n (LaurentPolynomial.T k) = virDLoop n k := rfl
@[simp] theorem virDPoly_zero (n : ℤ) : virDPoly n 0 = 0 := by simp [virDPoly_def]
@[simp] theorem virDPoly_add (n : ℤ) (f g : ℂ[T;T⁻¹]) :
    virDPoly n (f + g) = virDPoly n f + virDPoly n g := by
  simp [virDPoly_def, TensorProduct.add_tmul]
@[simp] theorem virDPoly_sub (n : ℤ) (f g : ℂ[T;T⁻¹]) :
    virDPoly n (f - g) = virDPoly n f - virDPoly n g := by
  simp [virDPoly_def, TensorProduct.sub_tmul]
@[simp] theorem virDPoly_neg (n : ℤ) (f : ℂ[T;T⁻¹]) :
    virDPoly n (-f) = -virDPoly n f := by simp [virDPoly_def, TensorProduct.neg_tmul]
@[simp] theorem virDPoly_smul (n : ℤ) (c : ℂ) (f : ℂ[T;T⁻¹]) :
    virDPoly n (c • f) = c • virDPoly n f := by simp [virDPoly_def, TensorProduct.smul_tmul']

@[simp] theorem virCPoly_T (k : ℤ) : virCPoly (LaurentPolynomial.T k) = virCLoop k := rfl
@[simp] theorem virCPoly_zero : virCPoly 0 = 0 := by simp [virCPoly_def]
@[simp] theorem virCPoly_add (f g : ℂ[T;T⁻¹]) :
    virCPoly (f + g) = virCPoly f + virCPoly g := by simp [virCPoly_def, TensorProduct.add_tmul]
@[simp] theorem virCPoly_smul (c : ℂ) (f : ℂ[T;T⁻¹]) :
    virCPoly (c • f) = c • virCPoly f := by simp [virCPoly_def, TensorProduct.smul_tmul']

/-- Lie bracket of loop Virasoro generators:
`⁅virDLoop i k, virDLoop j l⁆ = (j - i) • virDLoop (i + j) (k + l) +
  δ_{i,-j} ((i^3 - i)/12) • virCLoop (k + l)`. -/
@[simp] theorem lie_virDLoop (i k j l : ℤ) :
    ⁅virDLoop i k, virDLoop j l⁆ =
      ((j - i : ℤ) : ℂ) • virDLoop (i + j) (k + l) +
        (if i + j = 0 then (((i : ℂ) ^ 3 - (i : ℂ)) / 12) else 0) • virCLoop (k + l) := by
  simp only [virDLoop_def, virCLoop_def, LieAlgebra.ExtendScalars.bracket_tmul,
    AddMonoidAlgebra.single_mul_single, mul_one, lie_virDGen, TensorProduct.tmul_add,
    TensorProduct.tmul_smul]

@[simp] theorem lie_virCPoly_left (f : ℂ[T;T⁻¹]) (x : LoopVirasoro) : ⁅virCPoly f, x⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul g v =>
    rw [virCPoly_def, LieAlgebra.ExtendScalars.bracket_tmul, lie_virCGen_left,
      TensorProduct.tmul_zero]
  | add _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]

@[simp] theorem lie_virCPoly_right (x : LoopVirasoro) (f : ℂ[T;T⁻¹]) : ⁅x, virCPoly f⁆ = 0 := by
  rw [← lie_skew, lie_virCPoly_left, neg_zero]

@[simp] theorem lie_virCLoop_left (k : ℤ) (x : LoopVirasoro) : ⁅virCLoop k, x⁆ = 0 :=
  lie_virCPoly_left (LaurentPolynomial.T k) x
@[simp] theorem lie_virCLoop_right (x : LoopVirasoro) (k : ℤ) : ⁅x, virCLoop k⁆ = 0 :=
  lie_virCPoly_right x (LaurentPolynomial.T k)
theorem lie_virDLoop_virCLoop (i k l : ℤ) : ⁅virDLoop i k, virCLoop l⁆ = 0 :=
  lie_virCLoop_right _ _
theorem lie_virCLoop_virDLoop (l i k : ℤ) : ⁅virCLoop l, virDLoop i k⁆ = 0 :=
  lie_virCLoop_left _ _
theorem lie_virCLoop_virCLoop (k l : ℤ) : ⁅virCLoop k, virCLoop l⁆ = 0 :=
  lie_virCLoop_left _ _

theorem lie_virDLoop_virDPoly (i k j : ℤ) (f : ℂ[T;T⁻¹]) :
    ⁅virDLoop i k, virDPoly j f⁆ =
      ((j - i : ℤ) : ℂ) • virDPoly (i + j) (LaurentPolynomial.T k * f) +
        (if i + j = 0 then (((i : ℂ) ^ 3 - (i : ℂ)) / 12) else 0) •
          virCPoly (LaurentPolynomial.T k * f) := by
  change ⁅AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virDGen i,
    (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] virDGen j⁆ = _
  rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_virDGen, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]; rfl

/-- Lie algebra embedding `LoopWitt →ₗ⁅ℂ⁆ LoopVirasoro` extending `wittToVirasoro` linearly over
`ℂ[t, t⁻¹]`. -/
noncomputable def loopWittToVirasoro : LoopWitt →ₗ⁅ℂ⁆ LoopVirasoro :=
  loopLieHom wittToVirasoro

@[simp] theorem loopWittToVirasoro_apply (n : ℤ) (hn : -1 ≤ n) (k : ℤ) :
    loopWittToVirasoro (D n hn k) = virDLoop n k := by
  change LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) wittToVirasoro.toLinearMap
    (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] wittGen n hn) = _
  rw [LinearMap.lTensor_tmul, LieHom.coe_toLinearMap, wittToVirasoro_apply]; rfl

@[simp] theorem loopWittToVirasoro_DPoly (n : ℤ) (hn : -1 ≤ n) (f : ℂ[T;T⁻¹]) :
    loopWittToVirasoro (DPoly n hn f) = virDPoly n f := by
  change LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) wittToVirasoro.toLinearMap
    ((f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] wittGen n hn) = _
  rw [LinearMap.lTensor_tmul, LieHom.coe_toLinearMap, wittToVirasoro_apply]; rfl

theorem loopWittToVirasoro_injective : Function.Injective loopWittToVirasoro :=
  injective_of_basis_comp loopWittBasis loopVirBasis loopWittToVirasoro.toLinearMap
    (fun q : WittIndex × ℤ ↦ (some q.1.1, q.2))
    (fun _ _ h ↦ Prod.ext (Subtype.ext (Option.some.inj (Prod.mk.inj h).1)) (Prod.mk.inj h).2)
    fun p ↦ by
      change loopWittToVirasoro (loopWittBasis p) = _
      rw [loopWittBasis_apply, loopWittToVirasoro_apply, loopVirBasis_some]

/-! ### 3. The Involution of Remark 5.1 -/

private noncomputable def virInvolutionLin : VirasoroAlgebra ℂ →ₗ[ℂ] VirasoroAlgebra ℂ :=
  virBasis.constr ℂ fun i : Option ℤ ↦ match i with | none => -virCGen | some n => -virDGen (-n)

private lemma virInvolutionLin_virCGen : virInvolutionLin virCGen = -virCGen := by
  dsimp only [virInvolutionLin]; rw [← virBasis_none, Module.Basis.constr_basis]

private lemma virInvolutionLin_virDGen (n : ℤ) : virInvolutionLin (virDGen n) = -virDGen (-n) := by
  dsimp only [virInvolutionLin]; rw [← virBasis_some n, Module.Basis.constr_basis]

private lemma virInvolutionLin_involutive (x : VirasoroAlgebra ℂ) :
    virInvolutionLin (virInvolutionLin x) = x := by
  conv_lhs => rw [basis_repr_sum virBasis x]
  rw [map_sum, map_sum]
  conv_rhs => rw [basis_repr_sum virBasis x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, map_smul]
  rcases i with _ | n
  · rw [virBasis_none, virInvolutionLin_virCGen, map_neg, virInvolutionLin_virCGen, neg_neg]
  · rw [virBasis_some, virInvolutionLin_virDGen, map_neg, virInvolutionLin_virDGen, neg_neg,
      neg_neg]

private lemma virInvolutionLin_lie (x y : VirasoroAlgebra ℂ) :
    virInvolutionLin ⁅x, y⁆ = ⁅virInvolutionLin x, virInvolutionLin y⁆ :=
  lieHom_map_lie_of_basis virBasis virInvolutionLin (fun a b ↦ by
    rcases a with _ | i <;> rcases b with _ | j
    · rw [virBasis_none, virInvolutionLin_virCGen, lie_self, map_zero, lie_self]
    · rw [virBasis_none, virBasis_some, virInvolutionLin_virCGen, virInvolutionLin_virDGen,
        lie_virCGen_virDGen, map_zero, neg_lie, lie_neg, neg_neg, lie_virCGen_virDGen]
    · rw [virBasis_none, virBasis_some, virInvolutionLin_virCGen, virInvolutionLin_virDGen,
        lie_virDGen_virCGen, map_zero, neg_lie, lie_neg, neg_neg, lie_virDGen_virCGen]
    · rw [virBasis_some, virBasis_some, virInvolutionLin_virDGen, virInvolutionLin_virDGen,
        neg_lie, lie_neg, neg_neg, lie_virDGen, lie_virDGen, map_add, map_smul, map_smul,
        virInvolutionLin_virDGen, virInvolutionLin_virCGen]
      have h1 : ((j - i : ℤ) : ℂ) • (-virDGen (-(i + j))) =
          ((-j - (-i) : ℤ) : ℂ) • virDGen (-i + -j) := by
        rw [smul_neg, ← neg_smul, show -(i + j) = -i + -j by omega]; congr 1; push_cast; ring
      have heq : (-i + -j = 0) ↔ (i + j = 0) := by omega
      have h2 : (if i + j = 0 then (((i : ℂ) ^ 3 - (i : ℂ)) / 12) else 0) • (-virCGen) =
          (if -i + -j = 0 then ((((-i : ℤ) : ℂ) ^ 3 - ((-i : ℤ) : ℂ)) / 12) else 0) •
            virCGen := by
        simp only [heq]; split_ifs
        · rw [smul_neg, ← neg_smul]; congr 1; push_cast; ring
        · rw [zero_smul, zero_smul]
      rw [h1, h2]) x y

/-- **Remark 5.1**: the Lie algebra involution of $Vir$ sending
$\mathrm{d}_n \mapsto -\mathrm{d}_{-n}$ and $\mathbf{c} \mapsto -\mathbf{c}$. -/
noncomputable def virInvolution : VirasoroAlgebra ℂ ≃ₗ⁅ℂ⁆ VirasoroAlgebra ℂ where
  toLinearMap := virInvolutionLin
  invFun := virInvolutionLin
  left_inv := virInvolutionLin_involutive
  right_inv := virInvolutionLin_involutive
  map_lie' {x y} := virInvolutionLin_lie x y

@[simp] theorem virInvolution_virCGen : virInvolution virCGen = -virCGen := virInvolutionLin_virCGen
@[simp] theorem virInvolution_virDGen (n : ℤ) : virInvolution (virDGen n) = -virDGen (-n) :=
  virInvolutionLin_virDGen n
@[simp] theorem virInvolution_involutive : Function.Involutive virInvolution :=
  virInvolution.left_inv
@[simp] theorem virInvolution_symm_apply (x : VirasoroAlgebra ℂ) :
    virInvolution.symm x = virInvolution x :=
  virInvolution.symm_apply_eq.mpr (virInvolution_involutive x).symm

private lemma loopVirInvolution_involutive_aux (x : LoopVirasoro) :
    loopLieHom virInvolution.toLieHom (loopLieHom virInvolution.toLieHom x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    change LinearMap.lTensor _ virInvolution.toLieHom.toLinearMap
        (LinearMap.lTensor _ virInvolution.toLieHom.toLinearMap (a ⊗ₜ[ℂ] u)) = a ⊗ₜ[ℂ] u
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]; congr 1; exact virInvolution_involutive u
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- **Remark 5.1**: the Lie algebra involution of `LoopVirasoro` induced by `virInvolution`,
sending $\mathrm{D}(n, k) \mapsto -\mathrm{D}(-n, k)$ and
$\mathbf{c} \otimes t^k \mapsto -\mathbf{c} \otimes t^k$. -/
noncomputable def loopVirInvolution : LoopVirasoro ≃ₗ⁅ℂ⁆ LoopVirasoro where
  toLieHom := loopLieHom virInvolution.toLieHom
  invFun := loopLieHom virInvolution.toLieHom
  left_inv := loopVirInvolution_involutive_aux
  right_inv := loopVirInvolution_involutive_aux

@[simp] theorem loopVirInvolution_virDLoop (n k : ℤ) :
    loopVirInvolution (virDLoop n k) = -virDLoop (-n) k := by
  change LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) virInvolution.toLieHom.toLinearMap
    (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virDGen n) = _
  rw [LinearMap.lTensor_tmul]
  change AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virInvolution (virDGen n) = _
  rw [virInvolution_virDGen, TensorProduct.tmul_neg]; rfl

@[simp] theorem loopVirInvolution_virCLoop (k : ℤ) :
    loopVirInvolution (virCLoop k) = -virCLoop k := by
  change LinearMap.lTensor (AddMonoidAlgebra ℂ ℤ) virInvolution.toLieHom.toLinearMap
    (AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virCGen) = _
  rw [LinearMap.lTensor_tmul]
  change AddMonoidAlgebra.single k (1 : ℂ) ⊗ₜ[ℂ] virInvolution virCGen = _
  rw [virInvolution_virCGen, TensorProduct.tmul_neg]; rfl

@[simp] theorem loopVirInvolution_involutive : Function.Involutive loopVirInvolution :=
  loopVirInvolution.left_inv
@[simp] theorem loopVirInvolution_symm_apply (x : LoopVirasoro) :
    loopVirInvolution.symm x = loopVirInvolution x :=
  loopVirInvolution.symm_apply_eq.mpr (loopVirInvolution_involutive x).symm

/-! ### 4. Whittaker Pairs $(\mathfrak{L}, \mathfrak{L}_{\ge N})$ and
$(\mathfrak{L}, \mathfrak{L}_{\le -N})$ -/

private noncomputable def virDegLieSubalgebra (P : ℤ → Prop)
    (hP : ∀ i j : ℤ, P i → P j → P (i + j)) : LieSubalgebra ℂ LoopVirasoro where
  __ := Submodule.span ℂ
    {x : LoopVirasoro | (∃ i k : ℤ, P i ∧ x = virDLoop i k) ∨ ∃ k : ℤ, x = virCLoop k}
  lie_mem' {x y} hx hy :=
    lie_span_mem_span _ _ _ (fun u hu v hv ↦ by
      rcases hu with ⟨i, k, hi, rfl⟩ | ⟨k, rfl⟩ <;>
        rcases hv with ⟨j, l, hj, rfl⟩ | ⟨l, rfl⟩
      · rw [lie_virDLoop]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Or.inl ⟨i + j, k + l, hP i j hi hj, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k + l, rfl⟩)))
      all_goals simp) hx hy

/-- The subalgebra $\mathfrak{L}_{\ge N} = \mathrm{Span}_{\mathbb{C}}\{\mathrm{d}_i \otimes t^k,
\mathbf{c} \otimes t^k \mid i \ge N, k \in \mathbb{Z}\}$ of `LoopVirasoro`. -/
noncomputable def LGe (N : ℕ) : LieSubalgebra ℂ LoopVirasoro :=
  virDegLieSubalgebra (fun i ↦ (N : ℤ) ≤ i) (fun _ _ hi hj ↦ by omega)

lemma virDLoop_mem_LGe {N : ℕ} {i : ℤ} (hi : (N : ℤ) ≤ i) (k : ℤ) :
    virDLoop i k ∈ LGe N := Submodule.subset_span (Or.inl ⟨i, k, hi, rfl⟩)

lemma virCLoop_mem_LGe (N : ℕ) (k : ℤ) : virCLoop k ∈ LGe N :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

private noncomputable def tmulVirLin (v : VirasoroAlgebra ℂ) : ℂ[T;T⁻¹] →ₗ[ℂ] LoopVirasoro where
  toFun f := (f : AddMonoidAlgebra ℂ ℤ) ⊗ₜ[ℂ] v
  map_add' _ _ := by simp [TensorProduct.add_tmul]
  map_smul' _ _ := by simp [TensorProduct.smul_tmul']

private lemma tmulVirLin_mem_LGe {N : ℕ} {v : VirasoroAlgebra ℂ}
    (hv : ∀ r : ℤ, AddMonoidAlgebra.single r (1 : ℂ) ⊗ₜ[ℂ] v ∈ LGe N) (f : ℂ[T;T⁻¹]) :
    tmulVirLin v f ∈ LGe N := by
  rw [laurent_eq_sum_coeff f, map_sum]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (hv r)

lemma virDPoly_mem_LGe {N : ℕ} {i : ℤ} (hi : (N : ℤ) ≤ i) (f : ℂ[T;T⁻¹]) :
    virDPoly i f ∈ LGe N := tmulVirLin_mem_LGe (virDLoop_mem_LGe hi) f

lemma virCPoly_mem_LGe (N : ℕ) (f : ℂ[T;T⁻¹]) : virCPoly f ∈ LGe N :=
  tmulVirLin_mem_LGe (virCLoop_mem_LGe N) f

/-- The subalgebra $\mathfrak{L}_{\le -N} = \mathrm{Span}_{\mathbb{C}}\{\mathrm{d}_i \otimes t^k,
\mathbf{c} \otimes t^k \mid i \le -N, k \in \mathbb{Z}\}$ of `LoopVirasoro`. -/
noncomputable def LLeNeg (N : ℕ) : LieSubalgebra ℂ LoopVirasoro :=
  virDegLieSubalgebra (fun i ↦ i ≤ -(N : ℤ)) (fun _ _ hi hj ↦ by omega)
lemma virDLoop_mem_LLeNeg {N : ℕ} {i : ℤ} (hi : i ≤ -(N : ℤ)) (k : ℤ) :
    virDLoop i k ∈ LLeNeg N := Submodule.subset_span (Or.inl ⟨i, k, hi, rfl⟩)
lemma virCLoop_mem_LLeNeg (N : ℕ) (k : ℤ) : virCLoop k ∈ LLeNeg N :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

theorem mem_LGe_iff_loopVirInvolution_mem_LLeNeg (N : ℕ) (x : LoopVirasoro) :
    x ∈ LGe N ↔ loopVirInvolution x ∈ LLeNeg N := by
  constructor <;> intro hx
  · refine lieEquiv_span_mem_subalgebra loopVirInvolution.toLieHom _ (LLeNeg N) ?_ hx
    rintro _ (⟨i, k, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [LieEquiv.coe_toLieHom, loopVirInvolution_virDLoop]
      exact (LLeNeg N).neg_mem (virDLoop_mem_LLeNeg (by omega) k)
    · rw [LieEquiv.coe_toLieHom, loopVirInvolution_virCLoop]
      exact (LLeNeg N).neg_mem (virCLoop_mem_LLeNeg N k)
  · rw [← loopVirInvolution_involutive x]
    refine lieEquiv_span_mem_subalgebra loopVirInvolution.toLieHom _ (LGe N) ?_ hx
    rintro _ (⟨i, k, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [LieEquiv.coe_toLieHom, loopVirInvolution_virDLoop]
      exact (LGe N).neg_mem (virDLoop_mem_LGe (by omega) k)
    · rw [LieEquiv.coe_toLieHom, loopVirInvolution_virCLoop]
      exact (LGe N).neg_mem (virCLoop_mem_LGe N k)

theorem mem_LLeNeg_iff_loopVirInvolution_mem_LGe (N : ℕ) (x : LoopVirasoro) :
    x ∈ LLeNeg N ↔ loopVirInvolution x ∈ LGe N := by
  simpa [loopVirInvolution_involutive x] using
    (mem_LGe_iff_loopVirInvolution_mem_LLeNeg N (loopVirInvolution x)).symm

/-- Degree indices $r < N$ for the complementary submodule $\mathfrak{L}_{< N}$. -/
abbrev LtIntDeg (N : ℕ) := {r : ℤ // r < (N : ℤ)}

/-- Complementary submodule $\mathfrak{L}_{< N} = \mathrm{Span}_{\mathbb{C}}\{\mathrm{d}_r \otimes
t^k \mid r < N, k \in \mathbb{Z}\}$ of $\mathfrak{L}_{\ge N}$ in `LoopVirasoro`. -/
noncomputable def LGeComplSubmodule (N : ℕ) : Submodule ℂ LoopVirasoro :=
  Submodule.span ℂ {x : LoopVirasoro | ∃ r k : ℤ, r < (N : ℤ) ∧ x = virDLoop r k}

lemma virDLoop_mem_LGeComplSubmodule {N : ℕ} {r : ℤ} (hr : r < (N : ℤ)) (k : ℤ) :
    virDLoop r k ∈ LGeComplSubmodule N := Submodule.subset_span ⟨r, k, hr, rfl⟩

private def isLGeComplIdx (N : ℕ) : Option ℤ × ℤ → Prop
  | (some r, _) => r < (N : ℤ)
  | (none, _) => False

private lemma LGeComplSubmodule_eq_span (N : ℕ) :
    LGeComplSubmodule N = Submodule.span ℂ (loopVirBasis '' {p | isLGeComplIdx N p}) := by
  apply le_antisymm
  · rw [LGeComplSubmodule, Submodule.span_le]
    rintro _ ⟨r, k, hr, rfl⟩; exact Submodule.subset_span ⟨(some r, k), hr, loopVirBasis_some r k⟩
  · rw [Submodule.span_le]; rintro _ ⟨⟨_ | r, k⟩, ho, rfl⟩
    · exact absurd ho id
    · rw [loopVirBasis_some]; exact virDLoop_mem_LGeComplSubmodule ho k

private lemma LGe_eq_span (N : ℕ) :
    (LGe N : Submodule ℂ LoopVirasoro) =
      Submodule.span ℂ (loopVirBasis '' {p | ¬ isLGeComplIdx N p}) := by
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ _; rw [Submodule.span_le]
    rintro _ (⟨i, k, hi, rfl⟩ | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨(some i, k), not_lt.mpr hi, loopVirBasis_some i k⟩
    · exact Submodule.subset_span ⟨(none, k), id, loopVirBasis_none k⟩
  · rw [Submodule.span_le]; rintro _ ⟨⟨_ | i, k⟩, ho, rfl⟩
    · rw [loopVirBasis_none]; exact virCLoop_mem_LGe N k
    · rw [loopVirBasis_some]; exact virDLoop_mem_LGe (not_lt.mp ho) k

private lemma isCompl_basis_span_compl_vir {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (s : Set ι) :
    IsCompl (Submodule.span ℂ (b '' s)) (Submodule.span ℂ (b '' sᶜ)) := by
  classical
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff]; ext x; simp only [Submodule.mem_inf, Submodule.mem_bot]; constructor
    · rintro ⟨hx₁, hx₂⟩; rw [Finsupp.mem_span_image_iff_linearCombination] at hx₁ hx₂
      rcases hx₁ with ⟨l₁, hl₁, rfl⟩; rcases hx₂ with ⟨l₂, hl₂, heq⟩
      obtain rfl := b.linearIndependent heq.symm
      have hzero : l₁ = 0 := Finsupp.ext fun i ↦ if hi : i ∈ l₁.support then
        absurd (hl₁ hi) (hl₂ hi) else Finsupp.notMem_support_iff.mp hi
      simp [hzero]
    · rintro rfl; simp
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ ↦ if hi : i ∈ s then
      Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)) else
      Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))

/-- Direct sum decomposition $\mathfrak{L} = \mathfrak{L}_{< N} \oplus \mathfrak{L}_{\ge N}$. -/
theorem isCompl_LGeComplSubmodule_LGe (N : ℕ) :
    IsCompl (LGeComplSubmodule N) (LGe N : Submodule ℂ LoopVirasoro) := by
  rw [LGeComplSubmodule_eq_span, LGe_eq_span]
  exact isCompl_basis_span_compl_vir loopVirBasis {p | isLGeComplIdx N p}

private noncomputable def basisOfSubmoduleSpanVir {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) : Module.Basis s ℂ (Submodule.span ℂ (b '' s)) :=
  (Module.Basis.span
    (b.linearIndependent.comp (Subtype.val : s → ι) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℂ) (Set.image_eq_range b s).symm))

private lemma coe_basisOfSubmoduleSpanVir {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis ι ℂ M) (s : Set ι) (x : s) :
    (basisOfSubmoduleSpanVir b s x : M) = b x.1 := by
  simp only [basisOfSubmoduleSpanVir, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply]; rfl

private def lgeComplEquiv (N : ℕ) : PBWMode (LtIntDeg N) ≃ {p | isLGeComplIdx N p} where
  toFun x := ⟨(some x.deg.1, x.mode), x.deg.2⟩
  invFun p := match h : p.1 with
    | (some r, k) => ⟨⟨r, by
        have hp := p.2; dsimp [isLGeComplIdx] at hp; rw [h] at hp; exact hp⟩, k⟩
    | (none, _) => False.elim (by
        have hp := p.2; dsimp [isLGeComplIdx] at hp; rw [h] at hp; exact hp)
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨o, _⟩, ho⟩ ↦ by cases o with | none => exact False.elim ho | some _ => rfl

/-- Ordered `ℂ`-basis of $\mathfrak{L}_{< N}$ indexed by `PBWMode (LtIntDeg N)`. -/
noncomputable def LGeComplBasis (N : ℕ) :
    Module.Basis (PBWMode (LtIntDeg N)) ℂ (LGeComplSubmodule N) :=
  ((basisOfSubmoduleSpanVir loopVirBasis {p | isLGeComplIdx N p}).reindex
    (lgeComplEquiv N).symm).map (LinearEquiv.ofEq _ _ (LGeComplSubmodule_eq_span N).symm)

@[simp] theorem coe_LGeComplBasis (N : ℕ) (x : PBWMode (LtIntDeg N)) :
    (LGeComplBasis N x : LoopVirasoro) = virDLoop x.deg.1 x.mode := by
  rw [LGeComplBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanVir]
  exact loopVirBasis_some x.deg.1 x.mode

/-- Basis index type for $\mathfrak{L}_{\ge N}$ (`dIdx i k` for `i ≥ N`, `cIdx k` for `c ⊗ t^k`). -/
inductive GeVirIdx (N : ℕ) : Type
  | dIdx (i : GeDeg N) (k : ℤ)
  | cIdx (k : ℤ)
  deriving DecidableEq

/-- Equivalence between `GeVirIdx N` and `PBWMode (WithBot (GeDeg N))` inducing a linear order. -/
def geVirIdxToPBW (N : ℕ) : GeVirIdx N ≃ PBWMode (WithBot (GeDeg N)) where
  toFun | .dIdx i k => ⟨(i : WithBot (GeDeg N)), k⟩ | .cIdx k => ⟨⊥, k⟩
  invFun p := match p.deg with | (i : GeDeg N) => .dIdx i p.mode | ⊥ => .cIdx p.mode
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨(_ | _), _⟩ <;> rfl

noncomputable instance (N : ℕ) : LinearOrder (GeVirIdx N) :=
  LinearOrder.lift' (geVirIdxToPBW N) (geVirIdxToPBW N).injective

private def lgeIdxEquiv (N : ℕ) : GeVirIdx N ≃ {p | ¬ isLGeComplIdx N p} where
  toFun | .dIdx i k => ⟨(some i.1, k), not_lt.mpr i.2⟩ | .cIdx k => ⟨(none, k), id⟩
  invFun p := match h : p.1 with
    | (some i, k) => .dIdx ⟨i, by
        have hp := p.2; dsimp [isLGeComplIdx] at hp; rw [h] at hp; exact not_lt.mp hp⟩ k
    | (none, k) => .cIdx k
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨⟨o, _⟩, _⟩ ↦ by cases o <;> rfl

/-- Ordered `ℂ`-basis of $\mathfrak{L}_{\ge N}$ indexed by `GeVirIdx N`. -/
noncomputable def LGeBasis (N : ℕ) : Module.Basis (GeVirIdx N) ℂ (LGe N) :=
  ((basisOfSubmoduleSpanVir loopVirBasis {p | ¬ isLGeComplIdx N p}).reindex
    (lgeIdxEquiv N).symm).map (LinearEquiv.ofEq _ _ (LGe_eq_span N).symm)

@[simp] theorem coe_LGeBasis_dIdx (N : ℕ) (i : GeDeg N) (k : ℤ) :
    (LGeBasis N (.dIdx i k) : LoopVirasoro) = virDLoop i.1 k := by
  rw [LGeBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanVir]
  exact loopVirBasis_some i.1 k

@[simp] theorem coe_LGeBasis_cIdx (N : ℕ) (k : ℤ) :
    (LGeBasis N (.cIdx k) : LoopVirasoro) = virCLoop k := by
  rw [LGeBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm, coe_basisOfSubmoduleSpanVir]
  exact loopVirBasis_none k

theorem LGe_induction {N : ℕ} (P : LGe N → Prop)
    (h0 : P 0) (hc : ∀ k : ℤ, P ⟨virCLoop k, virCLoop_mem_LGe N k⟩)
    (hd : ∀ (i : ℤ) (hi : (N : ℤ) ≤ i) (k : ℤ), P ⟨virDLoop i k, virDLoop_mem_LGe hi k⟩)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : ℂ) x, P x → P (a • x))
    (x : LGe N) : P x := by
  rw [← (LGeBasis N).linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_induction _ P hadd h0 fun q _ ↦ hsmul _ _ ?_
  cases q with
  | cIdx k =>
    rw [show LGeBasis N (.cIdx k) = ⟨virCLoop k, virCLoop_mem_LGe N k⟩ from
      Subtype.ext (coe_LGeBasis_cIdx N k)]; exact hc k
  | dIdx i k =>
    rw [show LGeBasis N (.dIdx i k) = ⟨virDLoop i.1 k, virDLoop_mem_LGe i.2 k⟩ from
      Subtype.ext (coe_LGeBasis_dIdx N i k)]; exact hd i.1 i.2 k

/-- The PBW basis of $W(\mathfrak{L}_{\ge N}, \phi)$ indexed by `PBWMode (LtIntDeg N) →₀ ℕ`. -/
noncomputable def LGePBWBasis (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    Module.Basis (PBWMode (LtIntDeg N) →₀ ℕ) ℂ (UniversalWhittakerModule (LGe N) φ) :=
  pbwBasisVec (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N)

theorem LGePBWBasis_apply (N : ℕ) (φ : WhittakerFunction (LGe N))
    (α : PBWMode (LtIntDeg N) →₀ ℕ) :
    LGePBWBasis N φ α =
      pbwMonomial ℂ LoopVirasoro (fun i ↦ (LGeComplBasis N i : LoopVirasoro))
        (α.toMultiset.sort (· ≤ ·)) • whittakerGen (LGe N) φ :=
  pbwBasisVec_apply (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) α

@[simp] theorem LGePBWBasis_zero (N : ℕ) (φ : WhittakerFunction (LGe N)) :
    LGePBWBasis N φ 0 = whittakerGen (LGe N) φ :=
  pbwBasisVec_zero (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N)

theorem pbwBasisVec_LGe_eq (N : ℕ) (φ : WhittakerFunction (LGe N)) (α : PBWMode (LtIntDeg N) →₀ ℕ) :
    pbwBasisVec (LGe N) φ (isCompl_LGeComplSubmodule_LGe N) (LGeComplBasis N) (LGeBasis N) α =
      LGePBWBasis N φ α := by
  rw [pbwBasisVec_apply, LGePBWBasis_apply]

/-! ### 5. Whittaker Pairs and Mode Functionals $\phi_n$ -/

private noncomputable def loopVirDegGe (d : ℤ) : Submodule ℂ LoopVirasoro :=
  Submodule.span ℂ
    {x : LoopVirasoro | (∃ i k : ℤ, d ≤ i ∧ x = virDLoop i k) ∨ ∃ k : ℤ, x = virCLoop k}

private lemma virDLoop_mem_loopVirDegGe {d i : ℤ} (hd : d ≤ i) (k : ℤ) :
    virDLoop i k ∈ loopVirDegGe d := Submodule.subset_span (Or.inl ⟨i, k, hd, rfl⟩)

private lemma exists_loopVirDegGe (z : LoopVirasoro) : ∃ d₀ : ℤ, z ∈ loopVirDegGe d₀ := by
  let degW : Option ℤ × ℤ → ℤ := fun q ↦ match q.1 with | some j => |j| | none => 0
  let d₀ : ℤ := -(∑ q ∈ (loopVirBasis.repr z).support, degW q)
  refine ⟨d₀, ?_⟩
  rw [← loopVirBasis.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem (loopVirDegGe d₀) fun ⟨o, k⟩ hp ↦ Submodule.smul_mem _ _ ?_
  rcases o with _ | i
  · rw [loopVirBasis_none]; exact Submodule.subset_span (Or.inr ⟨k, rfl⟩)
  · rw [loopVirBasis_some]
    have hs : |i| ≤ ∑ q ∈ (loopVirBasis.repr z).support, degW q :=
      Finset.single_le_sum (f := degW) (fun q _ ↦ by rcases q with ⟨_ | _, _⟩ <;> simp [degW]) hp
    exact virDLoop_mem_loopVirDegGe (abs_le.mp hs).1 k

private lemma foldr_bracket_mk_LGe (N : ℕ) (xs : List (LGe N)) (z : LoopVirasoro) :
    xs.foldr (fun (x : LGe N) (q : LoopVirasoro ⧸ (LGe N).toLieSubmodule) ↦ ⁅x, q⁆)
        (Submodule.Quotient.mk z : LoopVirasoro ⧸ (LGe N).toLieSubmodule) =
      Submodule.Quotient.mk
        (xs.foldr (fun (x : LGe N) (t : LoopVirasoro) ↦ ⁅(x : LoopVirasoro), t⁆) z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    rfl

private lemma foldr_LGe_mem_loopVirDegGe {N : ℕ} (xs : List (LGe N)) {d₀ : ℤ} {z : LoopVirasoro}
    (hz : z ∈ loopVirDegGe d₀) :
    xs.foldr (fun (x : LGe N) (t : LoopVirasoro) ↦ ⁅(x : LoopVirasoro), t⁆) z ∈
      loopVirDegGe (d₀ + (xs.length : ℤ) * (N : ℤ)) := by
  induction xs with
  | nil => simpa using hz
  | cons x xs ih =>
    rw [List.foldr_cons, List.length_cons]
    have hmem :
        ⁅(x : LoopVirasoro),
          xs.foldr (fun (y : LGe N) (t : LoopVirasoro) ↦ ⁅(y : LoopVirasoro), t⁆) z⁆ ∈
          loopVirDegGe (d₀ + (xs.length : ℤ) * (N : ℤ) + (N : ℤ)) :=
      lie_span_mem_span _ _ _ (fun u hu v hv ↦ by
        rcases hu with ⟨i, k, hiN, rfl⟩ | ⟨k, rfl⟩ <;>
          rcases hv with ⟨r, l, hdr, rfl⟩ | ⟨l, rfl⟩
        · rw [lie_virDLoop]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (virDLoop_mem_loopVirDegGe (by omega) (k + l)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k + l, rfl⟩)))
        all_goals simp) x.property ih
    rwa [show d₀ + (xs.length : ℤ) * (N : ℤ) + (N : ℤ) =
        d₀ + ((xs.length + 1 : ℕ) : ℤ) * (N : ℤ) by push_cast; ring] at hmem

private noncomputable def LGePureDGe (d : ℤ) : Submodule ℂ LoopVirasoro :=
  Submodule.span ℂ {x : LoopVirasoro | ∃ i k : ℤ, d ≤ i ∧ x = virDLoop i k}

private lemma lowerCentralSeries_LGe_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (LieModule.lowerCentralSeries ℂ (LGe N) (LGe N) (k + 1) : Submodule ℂ (LGe N)).map
        (LGe N).subtype ≤ LGePureDGe (((k + 2 : ℕ) : ℤ) * (N : ℤ)) := by
  have hstep : ∀ {d : ℤ}, (N : ℤ) ≤ d → ∀ {x y : LoopVirasoro},
      x ∈ LGe N → y ∈ LGePureDGe d → ⁅x, y⁆ ∈ LGePureDGe (d + (N : ℤ)) := fun {d} hd {x y} hx hy ↦
    lie_span_mem_span _ _ _ (fun u hu v hv ↦ by
      rcases hv with ⟨j, l, hdj, rfl⟩; rcases hu with ⟨i, r, hiN, rfl⟩ | ⟨r, rfl⟩
      · rw [lie_virDLoop, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i + j, r + l, by omega, rfl⟩)
      · simp) hx hy
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      Submodule.map_le_iff_le_comap]
    change LieSubmodule.toSubmodule ⁅(⊤ : LieIdeal ℂ (LGe N)), (⊤ : LieIdeal ℂ (LGe N))⁆ ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro _ ⟨⟨⟨x, hx⟩, _⟩, ⟨⟨y, hy⟩, _⟩, rfl⟩
    exact lie_span_mem_span _ _ _ (fun u hu v hv ↦ by
      rcases hu with ⟨i, r, hiN, rfl⟩ | ⟨r, rfl⟩ <;>
        rcases hv with ⟨j, l, hjN, rfl⟩ | ⟨l, rfl⟩
      · rw [lie_virDLoop, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul, add_zero]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i + j, r + l, by push_cast; linarith, rfl⟩)
      all_goals simp) hx hy
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, Submodule.map_le_iff_le_comap]
    change LieSubmodule.toSubmodule
      ⁅(⊤ : LieIdeal ℂ (LGe N)), LieModule.lowerCentralSeries ℂ (LGe N) (LGe N) (k + 1)⁆ ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hbr := hstep (by push_cast; nlinarith) (x : LGe N).property
      (ih (Submodule.mem_map_of_mem y.property))
    rwa [show ((k + 2 : ℕ) : ℤ) * (N : ℤ) + (N : ℤ) = ((k + 1 + 2 : ℕ) : ℤ) * (N : ℤ) by
      push_cast; ring] at hbr

private lemma repr_eq_zero_of_mem_LGePureDGe {d : ℤ} {z : LoopVirasoro}
    (hz : z ∈ LGePureDGe d) {p : Option ℤ × ℤ} (hp : ∀ j : ℤ, d ≤ j → (some j, p.2) ≠ p) :
    (loopVirBasis.repr z) p = 0 := by
  induction hz using Submodule.span_induction with
  | mem _ hq =>
    rcases hq with ⟨j, l, hj, rfl⟩
    rw [← loopVirBasis_some j l, loopVirBasis.repr_self, Finsupp.single_apply]
    have hne : (some j, l) ≠ p := fun h ↦ hp j hj (Prod.ext (Prod.mk.inj h).1 rfl)
    simp [hne]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂, add_zero]
  | smul c _ _ ih => rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ih, smul_zero]

/-- $(\mathfrak{L}, \mathfrak{L}_{\ge N})$ is a Whittaker pair for every $N \ge 1$. -/
theorem LGeWhittakerPair {N : ℕ} (hN : 1 ≤ N) : IsWhittakerPair LoopVirasoro (LGe N) := by
  refine ⟨?_, ?_⟩
  · intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨d₀, hz⟩ := exists_loopVirDegGe z
    let j : ℕ := ((N : ℤ) - d₀).toNat + 1; refine ⟨j, fun xs hxs ↦ ?_⟩
    rw [foldr_bracket_mk_LGe, Submodule.Quotient.mk_eq_zero]
    have hmem := foldr_LGe_mem_loopVirDegGe xs hz
    rw [hxs] at hmem
    have hle : loopVirDegGe (d₀ + (j : ℤ) * (N : ℤ)) ≤ (LGe N : Submodule ℂ LoopVirasoro) := by
      rw [loopVirDegGe, Submodule.span_le]; rintro _ (⟨i, k, hdi, rfl⟩ | ⟨k, rfl⟩)
      · have hj1 : ((N : ℤ) - d₀) ≤ ((j : ℕ) : ℤ) := by
          dsimp [j]; have := Int.self_le_toNat ((N : ℤ) - d₀); omega
        have hjN : (j : ℤ) * 1 ≤ (j : ℤ) * (N : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ N) (by positivity)
        exact virDLoop_mem_LGe (by linarith) k
      · exact virCLoop_mem_LGe N k
    exact hle hmem
  · rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_iInf] at hx
    ext1; change (x : LoopVirasoro) = 0; apply loopVirBasis.repr.injective; ext p
    simp only [map_zero, Finsupp.zero_apply]; rcases p with ⟨_ | i, r⟩
    · exact repr_eq_zero_of_mem_LGePureDGe
        (lowerCentralSeries_LGe_le hN 0 (Submodule.mem_map_of_mem (hx 1)))
        (fun _ _ h ↦ by cases (Prod.mk.inj h).1)
    · let k : ℕ := i.toNat; have hk1 : i ≤ (k : ℤ) := Int.self_le_toNat i
      have hprod : ((k + 2 : ℕ) : ℤ) * 1 ≤ ((k + 2 : ℕ) : ℤ) * (N : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ N) (by positivity)
      exact repr_eq_zero_of_mem_LGePureDGe
        (lowerCentralSeries_LGe_le hN k (Submodule.mem_map_of_mem (hx (k + 1))))
        (fun j hj h ↦ by
          have : j = i := Option.some.inj (Prod.mk.inj h).1; push_cast at hprod hj; omega)

private theorem isWhittakerPair_of_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {a₁ a₂ : LieSubalgebra ℂ L}
    (ha : ∀ x : L, x ∈ a₁ ↔ e x ∈ a₂) (hp : IsWhittakerPair L a₁) : IsWhittakerPair L a₂ := by
  let eSub : a₁ ≃ₗ⁅ℂ⁆ a₂ :=
    { toFun := fun x ↦ ⟨e x.1, (ha x.1).mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (ha (e.symm y.1)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (e.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (e.right_inv y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul e c x.1)
      map_lie' := fun {x y} ↦ Subtype.ext (e.map_lie x.1 y.1) }
  let eQuot : (L ⧸ a₁.toLieSubmodule) →ₗ[ℂ] (L ⧸ a₂.toLieSubmodule) :=
    (a₁.toLieSubmodule).liftQ ((a₂.toLieSubmodule).mkQ.comp e.toLinearMap) fun z hz ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]; exact (ha z).mp hz
  have heQuot_lie (x : a₁) (q : L ⧸ a₁.toLieSubmodule) : eQuot ⁅x, q⁆ = ⁅eSub x, eQuot q⁆ := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (e ⁅(x : L), z⁆) = Submodule.Quotient.mk ⁅e (x : L), e z⁆
    rw [e.map_lie]
  refine ⟨fun q' ↦ ?_, ?_⟩
  · obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    obtain ⟨n, hn⟩ := hp.1 (Submodule.Quotient.mk (e.symm z'))
    have hfold : ∀ (xs : List a₂) (q : L ⧸ a₁.toLieSubmodule),
        xs.foldr (fun x q₂ ↦ ⁅x, q₂⁆) (eQuot q) =
          eQuot ((xs.map eSub.symm).foldr (fun y q₁ ↦ ⁅y, q₁⁆) q) := fun xs q ↦ by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.foldr_cons, List.map_cons, List.foldr_cons, ih, heQuot_lie,
          eSub.apply_symm_apply x]
    have hq : eQuot (Submodule.Quotient.mk (e.symm z')) = Submodule.Quotient.mk z' := by
      change Submodule.Quotient.mk (e (e.symm z')) = _; simp
    refine ⟨n, fun xs hxs ↦ ?_⟩
    rw [← hq, hfold xs (Submodule.Quotient.mk (e.symm z')),
      hn (xs.map eSub.symm) (by simp [hxs]), map_zero]
  · have hlcs : ∀ k (y : a₂), y ∈ LieModule.lowerCentralSeries ℂ a₂ a₂ k →
        eSub.symm y ∈ LieModule.lowerCentralSeries ℂ a₁ a₁ k := fun k ↦ by
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro y hy; rw [LieModule.lowerCentralSeries_succ] at hy
        change y ∈ LieSubmodule.toSubmodule
          ⁅(⊤ : LieIdeal ℂ a₂), LieModule.lowerCentralSeries ℂ a₂ a₂ k⁆ at hy
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hy
        refine Submodule.span_induction
          (p := fun w _ ↦ eSub.symm w ∈ LieModule.lowerCentralSeries ℂ a₁ a₁ (k + 1))
          (by rintro _ ⟨u, v, rfl⟩; rw [eSub.symm.map_lie, LieModule.lowerCentralSeries_succ]
              exact LieSubmodule.lie_mem_lie (by trivial) (ih v v.property))
          (by simp)
          (fun _ _ _ _ ih₁ ih₂ ↦ by
            rw [map_add]; exact (LieModule.lowerCentralSeries ℂ a₁ a₁ (k + 1)).add_mem ih₁ ih₂)
          (fun c _ _ ih₁ ↦ by
            rw [map_smul]; exact (LieModule.lowerCentralSeries ℂ a₁ a₁ (k + 1)).smul_mem c ih₁) hy
    rw [eq_bot_iff]; intro y hy; rw [LieSubmodule.mem_iInf] at hy
    have hmem1 : eSub.symm y ∈ ⨅ i : ℕ, LieModule.lowerCentralSeries ℂ a₁ a₁ i := by
      rw [LieSubmodule.mem_iInf]; exact fun k ↦ hlcs k y (hy k)
    rw [hp.2, LieSubmodule.mem_bot] at hmem1; exact eSub.symm.injective (by simp [hmem1])

/-- **Remark 5.1**: $(\mathfrak{L}, \mathfrak{L}_{\le -N})$ is a Whittaker pair for
every $N \ge 1$. -/
theorem LLeNegWhittakerPair {N : ℕ} (hN : 1 ≤ N) : IsWhittakerPair LoopVirasoro (LLeNeg N) :=
  isWhittakerPair_of_lieEquiv loopVirInvolution
    (mem_LGe_iff_loopVirInvolution_mem_LLeNeg N) (LGeWhittakerPair hN)

/-- The induced linear functional $\phi_n \in \mathcal{A}^*$ ($n \ge N$) defined by
$\phi_n(t^r) = \phi(\mathrm{d}_n \otimes t^r)$. -/
noncomputable def LGeModeFun (N : ℕ) (φ : WhittakerFunction (LGe N)) (n : ℤ) (hn : (N : ℤ) ≤ n) :
    ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun r : ℤ ↦ φ.apply ⟨virDLoop n r, virDLoop_mem_LGe hn r⟩

@[simp] theorem LGeModeFun_T (N : ℕ) (φ : WhittakerFunction (LGe N)) (n : ℤ) (hn : (N : ℤ) ≤ n)
    (r : ℤ) :
    LGeModeFun N φ n hn (LaurentPolynomial.T r) = φ.apply ⟨virDLoop n r, virDLoop_mem_LGe hn r⟩ :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ r

theorem LGeModeFun_apply_virDPoly (N : ℕ) (φ : WhittakerFunction (LGe N)) (n : ℤ)
    (hn : (N : ℤ) ≤ n) (f : ℂ[T;T⁻¹]) :
    φ.apply ⟨virDPoly n f, virDPoly_mem_LGe hn f⟩ = LGeModeFun N φ n hn f := by
  let g : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
    (φ.toLinearMap).comp ((tmulVirLin (virDGen n)).codRestrict
      (LGe N : Submodule ℂ LoopVirasoro) (fun p ↦ virDPoly_mem_LGe hn p))
  exact LinearMap.congr_fun (laurent_dual_ext fun r ↦ by
    change φ.apply ⟨virDPoly n (LaurentPolynomial.T r), _⟩ = _
    rw [LGeModeFun_T]; rfl : g = LGeModeFun N φ n hn) f

private lemma whittaker_mode_eq_zero_of_bracket {a : LieSubalgebra ℂ LoopVirasoro}
    (φ : WhittakerFunction a) {d₀ i m r : ℤ} (hsum : d₀ + m = i) (hm_ne : m - d₀ ≠ 0)
    (hi_ne : i ≠ 0) (hd₀ : virDLoop d₀ 0 ∈ a) (hm : virDLoop m r ∈ a) (hi : virDLoop i r ∈ a) :
    φ.apply ⟨virDLoop i r, hi⟩ = 0 := by
  let x : a := ⟨virDLoop d₀ 0, hd₀⟩; let y : a := ⟨virDLoop m r, hm⟩
  have hbr : ⁅x, y⁆ = ((m - d₀ : ℤ) : ℂ) • ⟨virDLoop i r, hi⟩ := by
    ext1; change ⁅virDLoop d₀ 0, virDLoop m r⁆ = ((m - d₀ : ℤ) : ℂ) • virDLoop i r
    rw [lie_virDLoop, hsum, zero_add, ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne),
      zero_smul, add_zero]
  have h0 : φ.apply ⁅x, y⁆ = 0 := φ.apply_lie x y
  rw [hbr, φ.apply_smul] at h0; exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hm_ne)

/-- For any Whittaker function $\phi : \mathfrak{L}_{\ge N} \to \mathbb{C}$ ($N \ge 1$),
$\phi_i = 0$ for all $i \ge 2N + 1$. -/
theorem LGeModeFun_eq_zero_of_ge_two_mul_add_one {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LGe N)) {i : ℤ} (hi : 2 * (N : ℤ) + 1 ≤ i) :
    LGeModeFun N φ i (by omega) = 0 := by
  refine laurent_dual_ext fun r ↦ ?_; rw [LGeModeFun_T, LinearMap.zero_apply]
  exact whittaker_mode_eq_zero_of_bracket φ (d₀ := (N : ℤ)) (m := i - (N : ℤ))
    (by omega) (by omega) (by omega) (virDLoop_mem_LGe le_rfl 0) (virDLoop_mem_LGe (by omega) r) _

/-- The induced linear functional $\phi_n \in \mathcal{A}^*$ ($n \le -N$) for a Whittaker function
on $\mathfrak{L}_{\le -N}$. -/
noncomputable def LLeNegModeFun (N : ℕ) (φ : WhittakerFunction (LLeNeg N))
    (n : ℤ) (hn : n ≤ -(N : ℤ)) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun r : ℤ ↦
    φ.apply ⟨virDLoop n r, virDLoop_mem_LLeNeg hn r⟩

@[simp] theorem LLeNegModeFun_T (N : ℕ) (φ : WhittakerFunction (LLeNeg N))
    (n : ℤ) (hn : n ≤ -(N : ℤ)) (r : ℤ) :
    LLeNegModeFun N φ n hn (LaurentPolynomial.T r) =
      φ.apply ⟨virDLoop n r, virDLoop_mem_LLeNeg hn r⟩ :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ r

theorem LLeNegModeFun_eq_zero_of_le_neg_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N)
    (φ : WhittakerFunction (LLeNeg N)) {i : ℤ} (hi : i ≤ -(2 * (N : ℤ) + 1)) :
    LLeNegModeFun N φ i (by omega) = 0 := by
  refine laurent_dual_ext fun r ↦ ?_; rw [LLeNegModeFun_T, LinearMap.zero_apply]
  exact whittaker_mode_eq_zero_of_bracket φ (d₀ := -(N : ℤ)) (m := i + (N : ℤ))
    (by omega) (by omega) (by omega) (virDLoop_mem_LLeNeg le_rfl 0)
    (virDLoop_mem_LLeNeg (by omega) r) _

end Papers.arxiv_2509_24574
