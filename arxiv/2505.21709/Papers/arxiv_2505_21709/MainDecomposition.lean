module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, A. Petravchuk, "Module
   structure of the Lie algebra $W_n(K)$ over $sl_n(K)$", arXiv:2505.21709,
   https://arxiv.org/abs/2505.21709. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21709.Defs
public import Papers.arxiv_2505_21709.MaximalVectors
public import Papers.arxiv_2505_21709.SemisimpleLemma

/-!
# Main Decomposition Theorem (Theorem 1) and Isomorphism Classification (Proposition 2)

This module connects the maximal-vector characterization in `MaximalVectors.lean` with the
highest-weight theory in `SemisimpleLemma.lean` via the canonical isomorphism
`glEquivW0 : gl_n(K) ≃ₗ⁅K⁆ W_n^{[0]}` from `Defs.lean`. It proves:

- **Theorem 1 (`Th1`)**: for $n \ge 2$ over an algebraically closed field $\mathbb{K}$ of
  characteristic zero, $W_n(\mathbb{K}) = \bigoplus_{j \ge -1} W_n^{[j]}$ with
  $W_n^{[0]} \simeq \mathfrak{gl}_n(\mathbb{K})$, each $W_n^{[j]}$ is finite-dimensional over
  $W_n^{[0]}$, and each $W_n^{[m]}$ ($m \ge 0$) decomposes as $W_n^{[m]} = M_m \oplus N_m$ into
  two irreducible $W_n^{[0]}$-submodules (which remain irreducible over $M_0 \simeq
  \mathfrak{sl}_n(\mathbb{K})$).
- **Proposition 2**: as $M_0 \simeq \mathfrak{sl}_n(\mathbb{K})$-modules, the $M_i$ are pairwise
  non-isomorphic, the $N_i$ are pairwise non-isomorphic, and $M_i \simeq N_j$ if and only if
  $n = 2$ and $j = i + 2$; over $W_n^{[0]} \simeq \mathfrak{gl}_n(\mathbb{K})$, $M_i$ and $N_j$
  are never isomorphic (including $M_i$ and $N_{i+2}$ for $n = 2$).
- **Submodule classification of $W_n^{[m]}$**: every $W_n^{[0]}$-submodule of $W_n^{[m]}$ is one
  of $0$, $M_m$, $N_m$, or $W_n^{[m]}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21709.GlModuleOfW0`: transports a $W_n^{[0]}$-module to a
  $\mathfrak{gl}_n(\mathbb{K})$-module along `glEquivW0`.
- `Papers.arxiv_2505_21709.eulerWeight`, `Papers.arxiv_2505_21709.divFreeWeight`: diagonal
  highest weights of $N_m$ and $M_m$.
- `Papers.arxiv_2505_21709.isIrreducible_divFreeWnSubmodule`,
  `Papers.arxiv_2505_21709.isIrreducible_eulerMultWnSubmodule`,
  `Papers.arxiv_2505_21709.isIrreducible_divFreeSubmodule`,
  `Papers.arxiv_2505_21709.isIrreducible_eulerMultSubmodule`: irreducibility of $M_m$ and $N_m$.
- `Papers.arxiv_2505_21709.theorem1_homComp_decomp`: Theorem 1 (`Th1`).
- `Papers.arxiv_2505_21709.isEmpty_divFree_M0Equiv_of_ne`,
  `Papers.arxiv_2505_21709.isEmpty_eulerMult_M0Equiv_of_ne`,
  `Papers.arxiv_2505_21709.nonempty_divFree_M0Equiv_eulerMult_iff`,
  `Papers.arxiv_2505_21709.isEmpty_divFree_W0Equiv_eulerMult`: Proposition 2.
- `Papers.arxiv_2505_21709.eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp`: classification
  of $W_n^{[0]}$-submodules of $W_n^{[m]}$.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Theorem 1 (`Th1`, lines 262–408): `theorem1_homComp_decomp`, `theorem1_homComp_decomp_sl`.
  - Proposition 2 (lines 463–473): `isEmpty_divFree_M0Equiv_of_ne`,
    `isEmpty_eulerMult_M0Equiv_of_ne`, `nonempty_divFree_M0Equiv_eulerMult_iff`,
    `isEmpty_divFree_W0Equiv_eulerMult`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_21709

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-! ### Part A: Transporting $W_n^{[0]}$-Modules to $\mathfrak{gl}_n$-Modules -/

/-- Wrapper equipping a $W_n^{[0]}$-module `M` with the induced $\mathfrak{gl}_n(K)$-module
structure via the canonical Lie algebra isomorphism `glEquivW0 K n`. -/
@[ext]
structure GlModuleOfW0 (K : Type*) [CommRing K] (n : ℕ) (M : Type*) where
  /-- Underlying element of the $W_n^{[0]}$-module `M`. -/
  val : M

section GlModuleOfW0Instances

variable {K : Type*} [CommRing K] {n : ℕ} {M : Type*}

instance instAddCommGroupGlModuleOfW0 [AddCommGroup M] :
    AddCommGroup (GlModuleOfW0 K n M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val
  nsmul_zero a := by ext; exact zero_nsmul a.val
  nsmul_succ k a := by ext; exact succ_nsmul a.val k
  zsmul_zero' a := by ext; exact zero_zsmul a.val
  zsmul_succ' k a := by ext; exact SubNegMonoid.zsmul_succ' k a.val
  zsmul_neg' k a := by ext; exact SubNegMonoid.zsmul_neg' k a.val

instance instModuleGlModuleOfW0 [AddCommGroup M] [Module K M] :
    Module K (GlModuleOfW0 K n M) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext; exact one_smul K x.val
  mul_smul a b x := by ext; exact mul_smul a b x.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a x y := by ext; exact smul_add a x.val y.val
  add_smul a b x := by ext; exact add_smul a b x.val
  zero_smul x := by ext; exact zero_smul K x.val

@[simp]
theorem GlModuleOfW0.val_zero [AddCommGroup M] : (0 : GlModuleOfW0 K n M).val = 0 := rfl

@[simp]
theorem GlModuleOfW0.val_add [AddCommGroup M] (x y : GlModuleOfW0 K n M) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem GlModuleOfW0.val_sub [AddCommGroup M] (x y : GlModuleOfW0 K n M) :
    (x - y).val = x.val - y.val := rfl

@[simp]
theorem GlModuleOfW0.val_neg [AddCommGroup M] (x : GlModuleOfW0 K n M) :
    (-x).val = -x.val := rfl

@[simp]
theorem GlModuleOfW0.val_smul [AddCommGroup M] [Module K M] (c : K) (x : GlModuleOfW0 K n M) :
    (c • x).val = c • x.val := rfl

/-- Underlying $K$-linear equivalence between `GlModuleOfW0 K n M` and `M`. -/
def GlModuleOfW0.toLinearEquiv [AddCommGroup M] [Module K M] :
    GlModuleOfW0 K n M ≃ₗ[K] M where
  toFun := GlModuleOfW0.val
  invFun := GlModuleOfW0.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFiniteGlModuleOfW0 [AddCommGroup M] [Module K M] [Module.Finite K M] :
    Module.Finite K (GlModuleOfW0 K n M) :=
  Module.Finite.equiv (GlModuleOfW0.toLinearEquiv (K := K) (n := n) (M := M)).symm

noncomputable instance instLieRingModuleGlModuleOfW0 [AddCommGroup M]
    [LieRingModule (W0Subalgebra K n) M] :
    LieRingModule (Matrix (Fin n) (Fin n) K) (GlModuleOfW0 K n M) where
  bracket A x := ⟨⁅glEquivW0 K n A, x.val⁆⟩
  add_lie A B x := by
    ext
    change ⁅glEquivW0 K n (A + B), x.val⁆ = ⁅glEquivW0 K n A, x.val⁆ + ⁅glEquivW0 K n B, x.val⁆
    rw [map_add, add_lie]
  lie_add A x y := by
    ext
    exact lie_add (glEquivW0 K n A) x.val y.val
  leibniz_lie A B x := by
    ext
    change ⁅glEquivW0 K n A, ⁅glEquivW0 K n B, x.val⁆⁆ =
      ⁅glEquivW0 K n ⁅A, B⁆, x.val⁆ + ⁅glEquivW0 K n B, ⁅glEquivW0 K n A, x.val⁆⁆
    rw [(glEquivW0 K n).map_lie, leibniz_lie]

@[simp]
theorem GlModuleOfW0.val_lie [AddCommGroup M] [LieRingModule (W0Subalgebra K n) M]
    (A : Matrix (Fin n) (Fin n) K) (x : GlModuleOfW0 K n M) :
    (⁅A, x⁆ : GlModuleOfW0 K n M).val = ⁅glEquivW0 K n A, x.val⁆ := rfl

noncomputable instance instLieModuleGlModuleOfW0 [AddCommGroup M] [Module K M]
    [LieRingModule (W0Subalgebra K n) M] [LieModule K (W0Subalgebra K n) M] :
    LieModule K (Matrix (Fin n) (Fin n) K) (GlModuleOfW0 K n M) where
  smul_lie c A x := by
    ext
    change ⁅glEquivW0 K n (c • A), x.val⁆ = c • ⁅glEquivW0 K n A, x.val⁆
    rw [map_smul, smul_lie]
  lie_smul c A x := by
    ext
    exact lie_smul c (glEquivW0 K n A) x.val

/-- Transfer of irreducibility from `GlModuleOfW0 K n M` over $\mathfrak{gl}_n(K)$ to `M` over
$W_n^{[0]}$. -/
theorem isIrreducible_of_glModuleOfW0 [AddCommGroup M] [Module K M]
    [LieRingModule (W0Subalgebra K n) M]
    (hirr : LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K) (GlModuleOfW0 K n M)) :
    LieModule.IsIrreducible K (W0Subalgebra K n) M := by
  have hbot : (⊥ : LieSubmodule K (W0Subalgebra K n) M) ≠ ⊤ := by
    intro h
    obtain ⟨P, Q, hPQ⟩ := hirr.exists_pair_ne
    have hnt : Nontrivial (GlModuleOfW0 K n M) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hPQ
      ext x
      simp [Subsingleton.elim x 0]
    obtain ⟨x, hx⟩ := exists_ne (0 : GlModuleOfW0 K n M)
    have hmem : x.val ∈ (⊥ : LieSubmodule K (W0Subalgebra K n) M) := by
      rw [h]
      exact LieSubmodule.mem_top _
    exact hx (GlModuleOfW0.ext ((LieSubmodule.mem_bot _).mp hmem))
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot⟩
      eq_bot_or_eq_top := fun N => ?_ }
  let N' : LieSubmodule K (Matrix (Fin n) (Fin n) K) (GlModuleOfW0 K n M) :=
    { carrier := {x : GlModuleOfW0 K n M | x.val ∈ N}
      zero_mem' := N.zero_mem
      add_mem' := fun ha hb => N.add_mem ha hb
      smul_mem' := fun c _ ha => N.smul_mem c ha
      lie_mem := fun {A _} hx => N.lie_mem (x := glEquivW0 K n A) hx }
  rcases hirr.eq_bot_or_eq_top N' with h0 | h1
  · left
    ext m
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hm
      have hmem : GlModuleOfW0.mk (K := K) (n := n) m ∈ N' := hm
      rw [h0, LieSubmodule.mem_bot] at hmem
      exact congrArg GlModuleOfW0.val hmem
    · rintro rfl
      exact N.zero_mem
  · right
    ext m
    simp only [LieSubmodule.mem_top, iff_true]
    have hmem : GlModuleOfW0.mk (K := K) (n := n) m ∈ N' := by
      rw [h1]
      exact LieSubmodule.mem_top _
    exact hmem

/-- Transfer of irreducibility from `GlModuleOfW0 K n M` over $\mathfrak{sl}_n(K)$ to `M` over
$M_0 \subseteq W_n^{[0]}$. -/
theorem isIrreducible_M0_of_sl_glModuleOfW0 [AddCommGroup M] [Module K M]
    [LieRingModule (W0Subalgebra K n) M]
    (hirr : LieModule.IsIrreducible K (LieAlgebra.SpecialLinear.sl (Fin n) K)
      (GlModuleOfW0 K n M)) :
    LieModule.IsIrreducible K (M0Subalgebra K n) M := by
  have hbot : (⊥ : LieSubmodule K (M0Subalgebra K n) M) ≠ ⊤ := by
    intro h
    obtain ⟨P, Q, hPQ⟩ := hirr.exists_pair_ne
    have hnt : Nontrivial (GlModuleOfW0 K n M) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hPQ
      ext x
      simp [Subsingleton.elim x 0]
    obtain ⟨x, hx⟩ := exists_ne (0 : GlModuleOfW0 K n M)
    have hmem : x.val ∈ (⊥ : LieSubmodule K (M0Subalgebra K n) M) := by
      rw [h]
      exact LieSubmodule.mem_top _
    exact hx (GlModuleOfW0.ext ((LieSubmodule.mem_bot _).mp hmem))
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot⟩
      eq_bot_or_eq_top := fun N => ?_ }
  let N' : LieSubmodule K (LieAlgebra.SpecialLinear.sl (Fin n) K) (GlModuleOfW0 K n M) :=
    { carrier := {x : GlModuleOfW0 K n M | x.val ∈ N}
      zero_mem' := N.zero_mem
      add_mem' := fun ha hb => N.add_mem ha hb
      smul_mem' := fun c _ ha => N.smul_mem c ha
      lie_mem := fun {A x} hx => by
        change (⁅(A : Matrix (Fin n) (Fin n) K), x⁆ : GlModuleOfW0 K n M).val ∈ N
        rw [GlModuleOfW0.val_lie, ← coe_slEquivM0]
        exact N.lie_mem (x := slEquivM0 K n A) hx }
  rcases hirr.eq_bot_or_eq_top N' with h0 | h1
  · left
    ext m
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hm
      have hmem : GlModuleOfW0.mk (K := K) (n := n) m ∈ N' := hm
      rw [h0, LieSubmodule.mem_bot] at hmem
      exact congrArg GlModuleOfW0.val hmem
    · rintro rfl
      exact N.zero_mem
  · right
    ext m
    simp only [LieSubmodule.mem_top, iff_true]
    have hmem : GlModuleOfW0.mk (K := K) (n := n) m ∈ N' := by
      rw [h1]
      exact LieSubmodule.mem_top _
    exact hmem

/-- Equivalence of existence of $M_0$-module isomorphisms and $\mathfrak{sl}_n(K)$-module
isomorphisms via `slEquivM0`. -/
theorem nonempty_M0Equiv_iff_nonempty_slEquiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [LieRingModule (W0Subalgebra K n) M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule (W0Subalgebra K n) M₂] :
    Nonempty (M₁ ≃ₗ⁅K,M0Subalgebra K n⁆ M₂) ↔
      Nonempty (GlModuleOfW0 K n M₁ ≃ₗ⁅K,LieAlgebra.SpecialLinear.sl (Fin n) K⁆
        GlModuleOfW0 K n M₂) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨{
      toFun := fun x => ⟨e x.val⟩
      invFun := fun y => ⟨e.symm y.val⟩
      left_inv := fun x => by ext; exact e.left_inv x.val
      right_inv := fun y => by ext; exact e.right_inv y.val
      map_add' := fun x y => by ext; exact map_add e x.val y.val
      map_smul' := fun c x => by ext; exact map_smul e c x.val
      map_lie' := fun {A} {x} => by
        ext
        change e ⁅glEquivW0 K n A.1, x.val⁆ = ⁅glEquivW0 K n A.1, e x.val⁆
        rw [← coe_slEquivM0]
        exact e.map_lie (slEquivM0 K n A) x.val }⟩
  · rintro ⟨e⟩
    refine ⟨{
      toFun := fun x => (e ⟨x⟩).val
      invFun := fun y => (e.symm ⟨y⟩).val
      left_inv := fun x => congrArg GlModuleOfW0.val (e.left_inv ⟨x⟩)
      right_inv := fun y => congrArg GlModuleOfW0.val (e.right_inv ⟨y⟩)
      map_add' := fun x y => congrArg GlModuleOfW0.val (map_add e ⟨x⟩ ⟨y⟩)
      map_smul' := fun c x => congrArg GlModuleOfW0.val (map_smul e c ⟨x⟩)
      map_lie' := fun {D} {x} => by
        let A := (slEquivM0 K n).symm D
        have hD : slEquivM0 K n A = D := (slEquivM0 K n).apply_symm_apply D
        have h1 : (e ⁅A, (⟨x⟩ : GlModuleOfW0 K n M₁)⁆).val =
            (⁅A, e ⟨x⟩⁆ : GlModuleOfW0 K n M₂).val :=
          congrArg GlModuleOfW0.val (e.map_lie A ⟨x⟩)
        change (e ⟨⁅(D : W0Subalgebra K n), x⁆⟩).val = ⁅(D : W0Subalgebra K n), (e ⟨x⟩).val⁆
        rw [← hD, coe_slEquivM0]
        exact h1 }⟩

end GlModuleOfW0Instances

/-! ### Part B: Highest Weights and Irreducibility of $M_m$ and $N_m$ (Theorem 1) -/

/-- The $\mathfrak{gl}_n$-highest weight $\mu^{(1)}$ of $N_m$, given by
$\mu^{(1)}(\alpha) = m \delta_{\alpha, 1}$. -/
def eulerWeight (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : Fin n → K :=
  fun α => if α = ⟨0, by omega⟩ then (m : K) else 0

/-- The $\mathfrak{gl}_n$-highest weight $\mu^{(2)}$ of $M_m$, given by
$\mu^{(2)}(\alpha) = (m + 1)\delta_{\alpha, 1} - \delta_{\alpha, n}$. -/
def divFreeWeight (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : Fin n → K :=
  fun α =>
    (if α = ⟨0, by omega⟩ then ((m + 1 : ℕ) : K) else 0) -
      (if α = ⟨n - 1, by omega⟩ then (1 : K) else 0)

section Theorem1Proof

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem glEquivW0_single_one (α β : Fin n) :
    (glEquivW0 K n (Matrix.single α β (1 : K)) : Wn K n) =
      (X α : MvPolynomial (Fin n) K) • pderiv (R := K) β := by
  rw [glEquivW0_single, map_one, one_mul]

omit [CharZero K] in
/-- The maximal vector $D_{\lambda_1} = x_1^m E_n \in N_m$ is a $\mathfrak{gl}_n$-highest-weight
vector of weight `eulerWeight K hn m`. -/
theorem isGlHighestWeightVector_eulerMaxVec (hn : 2 ≤ n) (m : ℕ) :
    TauCeti.IsGlHighestWeightVector (eulerWeight K hn m)
      (GlModuleOfW0.mk (K := K) (n := n)
        (⟨eulerMaxVec K hn m, eulerMaxVec_mem_eulerMultWnSubmodule hn m⟩ :
          eulerMultWnSubmodule K n m)) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hv : eulerMaxVec K hn m = 0 := congrArg (fun x => x.val.1) h0
    exact eulerMaxVec_ne_zero hn m hv
  · intro α
    ext1
    apply Subtype.ext
    change ⁅(glEquivW0 K n (Matrix.single α α (1 : K)) : Wn K n), eulerMaxVec K hn m⁆ =
      eulerWeight K hn m α • eulerMaxVec K hn m
    rw [glEquivW0_single_one]
    exact lie_diag_eulerMaxVec hn m α
  · intro α β hαβ
    ext1
    apply Subtype.ext
    change ⁅(glEquivW0 K n (Matrix.single α β (1 : K)) : Wn K n), eulerMaxVec K hn m⁆ = 0
    rw [glEquivW0_single_one]
    exact lie_upper_eulerMaxVec hn m hαβ

omit [CharZero K] in
/-- The maximal vector $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n} \in M_m$ is a
$\mathfrak{gl}_n$-highest-weight vector of weight `divFreeWeight K hn m`. -/
theorem isGlHighestWeightVector_divFreeMaxVec (hn : 2 ≤ n) (m : ℕ) :
    TauCeti.IsGlHighestWeightVector (divFreeWeight K hn m)
      (GlModuleOfW0.mk (K := K) (n := n)
        (⟨divFreeMaxVec K hn m, divFreeMaxVec_mem_divFreeWnSubmodule hn m⟩ :
          divFreeWnSubmodule K n m)) := by
  rw [TauCeti.isGlHighestWeightVector_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hv : divFreeMaxVec K hn m = 0 := congrArg (fun x => x.val.1) h0
    exact divFreeMaxVec_ne_zero hn m hv
  · intro α
    ext1
    apply Subtype.ext
    change ⁅(glEquivW0 K n (Matrix.single α α (1 : K)) : Wn K n), divFreeMaxVec K hn m⁆ =
      divFreeWeight K hn m α • divFreeMaxVec K hn m
    rw [glEquivW0_single_one]
    exact lie_diag_divFreeMaxVec hn m α
  · intro α β hαβ
    ext1
    apply Subtype.ext
    change ⁅(glEquivW0 K n (Matrix.single α β (1 : K)) : Wn K n), divFreeMaxVec K hn m⁆ = 0
    rw [glEquivW0_single_one]
    exact lie_upper_divFreeMaxVec hn m hαβ

omit [CharZero K] in
private theorem gl_one_lie_divFreeWnSubmodule (m : ℕ)
    (x : GlModuleOfW0 K n (divFreeWnSubmodule K n m)) :
    ⁅(1 : Matrix (Fin n) (Fin n) K), x⁆ = (m : K) • x := by
  ext1
  apply Subtype.ext
  change ⁅(glEquivW0 K n 1 : Wn K n), x.val.1⁆ = (m : K) • x.val.1
  rw [glEquivW0_one]
  have hmem : x.val.1 ∈ homComp K n (m : ℤ) := (mem_divFreeWnSubmodule_iff.mp x.val.2).1
  simpa using lie_euler_of_mem_homComp (K := K) (j := (m : ℤ)) hmem

omit [CharZero K] in
private theorem gl_one_lie_eulerMultWnSubmodule (m : ℕ)
    (x : GlModuleOfW0 K n (eulerMultWnSubmodule K n m)) :
    ⁅(1 : Matrix (Fin n) (Fin n) K), x⁆ = (m : K) • x := by
  ext1
  apply Subtype.ext
  change ⁅(glEquivW0 K n 1 : Wn K n), x.val.1⁆ = (m : K) • x.val.1
  rw [glEquivW0_one]
  have hmem : x.val.1 ∈ homComp K n (m : ℤ) :=
    mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp m x.val.2)
  simpa using lie_euler_of_mem_homComp (K := K) (j := (m : ℤ)) hmem

private instance instModuleFiniteDivFreeWnSubmodule (m : ℕ) :
    Module.Finite K (divFreeWnSubmodule K n m) := by
  have : Module.Finite K (divFreeSubmodule K n m) :=
    Module.Finite.of_injective (divFreeSubmodule K n m).toSubmodule.subtype Subtype.val_injective
  exact Module.Finite.equiv (divFreeSubmoduleEquiv K n m).toLinearEquiv

private instance instModuleFiniteEulerMultWnSubmodule (m : ℕ) :
    Module.Finite K (eulerMultWnSubmodule K n m) := by
  have : Module.Finite K (eulerMultSubmodule K n m) :=
    Module.Finite.of_injective (eulerMultSubmodule K n m).toSubmodule.subtype Subtype.val_injective
  exact Module.Finite.equiv (eulerMultSubmoduleEquiv K n m).toLinearEquiv

private theorem unique_glHighestWeightVector_divFree (hn : 2 ≤ n) (m : ℕ) :
    ∃ (mu : Fin n → K) (v : GlModuleOfW0 K n (divFreeWnSubmodule K n m)),
      TauCeti.IsGlHighestWeightVector mu v ∧
      ∀ (nu : Fin n → K) (w : GlModuleOfW0 K n (divFreeWnSubmodule K n m)),
        TauCeti.IsGlHighestWeightVector nu w → ∃ a : K, w = a • v := by
  refine ⟨divFreeWeight K hn m,
    GlModuleOfW0.mk ⟨divFreeMaxVec K hn m, divFreeMaxVec_mem_divFreeWnSubmodule hn m⟩,
    isGlHighestWeightVector_divFreeMaxVec hn m, ?_⟩
  intro nu w hw
  have hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, w.val.1⁆ = 0 := by
    intro α β hαβ
    have h0 := hw.lie_single_eq_zero hαβ
    have h1 : ⁅(glEquivW0 K n (Matrix.single α β (1 : K)) : Wn K n), w.val.1⁆ = 0 :=
      congrArg (fun x => x.val.1) h0
    rwa [glEquivW0_single_one] at h1
  obtain ⟨c, hc⟩ := eq_smul_divFreeMaxVec_of_mem_divFree hn w.val.2 hann
  exact ⟨c, by ext1; exact Subtype.ext hc⟩

private theorem unique_glHighestWeightVector_eulerMult (hn : 2 ≤ n) (m : ℕ) :
    ∃ (mu : Fin n → K) (v : GlModuleOfW0 K n (eulerMultWnSubmodule K n m)),
      TauCeti.IsGlHighestWeightVector mu v ∧
      ∀ (nu : Fin n → K) (w : GlModuleOfW0 K n (eulerMultWnSubmodule K n m)),
        TauCeti.IsGlHighestWeightVector nu w → ∃ a : K, w = a • v := by
  refine ⟨eulerWeight K hn m,
    GlModuleOfW0.mk ⟨eulerMaxVec K hn m, eulerMaxVec_mem_eulerMultWnSubmodule hn m⟩,
    isGlHighestWeightVector_eulerMaxVec hn m, ?_⟩
  intro nu w hw
  have hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, w.val.1⁆ = 0 := by
    intro α β hαβ
    have h0 := hw.lie_single_eq_zero hαβ
    have h1 : ⁅(glEquivW0 K n (Matrix.single α β (1 : K)) : Wn K n), w.val.1⁆ = 0 :=
      congrArg (fun x => x.val.1) h0
    rwa [glEquivW0_single_one] at h1
  obtain ⟨c, hc⟩ := eq_smul_eulerMaxVec_of_mem_eulerMult hn w.val.2 hann
  exact ⟨c, by ext1; exact Subtype.ext hc⟩

/-- $M_m$ is irreducible as a $\mathfrak{gl}_n(K)$-module (via `glEquivW0`). -/
theorem isIrreducible_gl_divFreeWnSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (GlModuleOfW0 K n (divFreeWnSubmodule K n m)) :=
  isIrreducible_of_unique_glHighestWeightVector
    ⟨(m : K), gl_one_lie_divFreeWnSubmodule m⟩
    (unique_glHighestWeightVector_divFree hn m)

/-- $N_m$ is irreducible as a $\mathfrak{gl}_n(K)$-module (via `glEquivW0`). -/
theorem isIrreducible_gl_eulerMultWnSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (Matrix (Fin n) (Fin n) K)
      (GlModuleOfW0 K n (eulerMultWnSubmodule K n m)) :=
  isIrreducible_of_unique_glHighestWeightVector
    ⟨(m : K), gl_one_lie_eulerMultWnSubmodule m⟩
    (unique_glHighestWeightVector_eulerMult hn m)

/-- $M_m$ is irreducible as a $W_n^{[0]}$-submodule of $W_n(K)$. -/
theorem isIrreducible_divFreeWnSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (W0Subalgebra K n) (divFreeWnSubmodule K n m) :=
  isIrreducible_of_glModuleOfW0 (isIrreducible_gl_divFreeWnSubmodule hn m)

/-- $N_m$ is irreducible as a $W_n^{[0]}$-submodule of $W_n(K)$. -/
theorem isIrreducible_eulerMultWnSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (W0Subalgebra K n) (eulerMultWnSubmodule K n m) :=
  isIrreducible_of_glModuleOfW0 (isIrreducible_gl_eulerMultWnSubmodule hn m)

/-- $M_m$ is irreducible as an $M_0 \simeq \mathfrak{sl}_n(K)$-module. -/
theorem isIrreducible_divFreeWnSubmodule_M0 [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (M0Subalgebra K n) (divFreeWnSubmodule K n m) :=
  isIrreducible_M0_of_sl_glModuleOfW0
    (isIrreducible_sl_of_unique_glHighestWeightVector
      ⟨(m : K), gl_one_lie_divFreeWnSubmodule m⟩
      (unique_glHighestWeightVector_divFree hn m))

/-- $N_m$ is irreducible as an $M_0 \simeq \mathfrak{sl}_n(K)$-module. -/
theorem isIrreducible_eulerMultWnSubmodule_M0 [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (M0Subalgebra K n) (eulerMultWnSubmodule K n m) :=
  isIrreducible_M0_of_sl_glModuleOfW0
    (isIrreducible_sl_of_unique_glHighestWeightVector
      ⟨(m : K), gl_one_lie_eulerMultWnSubmodule m⟩
      (unique_glHighestWeightVector_eulerMult hn m))

omit [CharZero K] in
private theorem isIrreducible_of_lieModuleEquiv {L M₁ M₂ : Type*}
    [LieRing L]
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂]
    (e : M₁ ≃ₗ⁅K,L⁆ M₂) (hirr : LieModule.IsIrreducible K L M₂) :
    LieModule.IsIrreducible K L M₁ := by
  have hbot : (⊥ : LieSubmodule K L M₁) ≠ ⊤ := by
    intro h
    obtain ⟨P, Q, hPQ⟩ := hirr.exists_pair_ne
    have hnt : Nontrivial M₂ := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hPQ
      ext x
      simp [Subsingleton.elim x 0]
    obtain ⟨y, hy⟩ := exists_ne (0 : M₂)
    have hmem : e.symm y ∈ (⊥ : LieSubmodule K L M₁) := by
      rw [h]
      exact LieSubmodule.mem_top _
    have h0 : e.symm y = 0 := (LieSubmodule.mem_bot _).mp hmem
    exact hy (by simpa [h0] using (e.apply_symm_apply y).symm)
  refine
    { exists_pair_ne := ⟨⊥, ⊤, hbot⟩
      eq_bot_or_eq_top := fun N => ?_ }
  rcases hirr.eq_bot_or_eq_top (N.map e.toLieModuleHom) with h0 | h1
  · left
    ext x
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hx
      have hemem : e x ∈ N.map e.toLieModuleHom := ⟨x, hx, rfl⟩
      rw [h0, LieSubmodule.mem_bot] at hemem
      exact e.injective (hemem.trans (map_zero e).symm)
    · rintro rfl
      exact N.zero_mem
  · right
    ext x
    simp only [LieSubmodule.mem_top, iff_true]
    have hemem : e x ∈ N.map e.toLieModuleHom := by
      rw [h1]
      exact LieSubmodule.mem_top _
    rcases hemem with ⟨y, hy, hyx⟩
    rwa [← e.injective hyx]

/-- $M_m$ is irreducible as a $W_n^{[0]}$-submodule of $W_n^{[m]}$. -/
theorem isIrreducible_divFreeSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (W0Subalgebra K n) (divFreeSubmodule K n m) :=
  isIrreducible_of_lieModuleEquiv (divFreeSubmoduleEquiv K n m)
    (isIrreducible_divFreeWnSubmodule hn m)

/-- $N_m$ is irreducible as a $W_n^{[0]}$-submodule of $W_n^{[m]}$. -/
theorem isIrreducible_eulerMultSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    LieModule.IsIrreducible K (W0Subalgebra K n) (eulerMultSubmodule K n m) :=
  isIrreducible_of_lieModuleEquiv (eulerMultSubmoduleEquiv K n m)
    (isIrreducible_eulerMultWnSubmodule hn m)

/-- **Theorem 1** (`Th1`, lines 262–273): for $n \ge 2$ over an algebraically closed field $K$ of
characteristic zero, the standard grading $W_n(K) = \bigoplus_{j \ge -1} W_n^{[j]}$ has linear
subalgebra $W_n^{[0]} \simeq \mathfrak{gl}_n(K)$, each homogeneous component $W_n^{[j]}$ is a
finite-dimensional $W_n^{[0]}$-module, and every $W_n^{[m]}$ ($m \ge 0$) is the direct sum
$W_n^{[m]} = M_m \oplus N_m$ of two irreducible $W_n^{[0]}$-submodules. -/
theorem theorem1_homComp_decomp [IsAlgClosed K] (hn : 2 ≤ n) :
    DirectSum.IsInternal (fun m : ℕ => homComp K n ((m : ℤ) - 1)) ∧
    Nonempty (W0Subalgebra K n ≃ₗ⁅K⁆ Matrix (Fin n) (Fin n) K) ∧
    (∀ j : ℤ, Module.Finite K (homCompLieSubmodule K n j)) ∧
    (∀ m : ℕ, IsCompl (divFreeSubmodule K n m) (eulerMultSubmodule K n m) ∧
      LieModule.IsIrreducible K (W0Subalgebra K n) (divFreeSubmodule K n m) ∧
      LieModule.IsIrreducible K (W0Subalgebra K n) (eulerMultSubmodule K n m)) := by
  refine ⟨directSum_isInternal_homComp, ⟨(glEquivW0 K n).symm⟩,
    fun j => instModuleFiniteHomCompLieSubmodule K n j, fun m => ?_⟩
  exact ⟨isCompl_divFree_eulerMult hn m, isIrreducible_divFreeSubmodule hn m,
    isIrreducible_eulerMultSubmodule hn m⟩

/-- Variant of Theorem 1 recording that the direct summands $M_m$ and $N_m$ remain irreducible
over the simple subalgebra $M_0 \simeq \mathfrak{sl}_n(K)$. -/
theorem theorem1_homComp_decomp_sl [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    IsCompl (divFreeSubmodule K n m) (eulerMultSubmodule K n m) ∧
    Nonempty (M0Subalgebra K n ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin n) K) ∧
    LieModule.IsIrreducible K (M0Subalgebra K n) (divFreeWnSubmodule K n m) ∧
    LieModule.IsIrreducible K (M0Subalgebra K n) (eulerMultWnSubmodule K n m) :=
  ⟨isCompl_divFree_eulerMult hn m, ⟨(slEquivM0 K n).symm⟩,
    isIrreducible_divFreeWnSubmodule_M0 hn m, isIrreducible_eulerMultWnSubmodule_M0 hn m⟩

/-! ### Part C: Isomorphism Classification of $M_i$ and $N_j$ (Proposition 2) -/

/-- **Proposition 2 (part 1)** (lines 463–465): for $i \ne j$, the $\mathfrak{sl}_n(K)$-modules
$M_i$ and $M_j$ are non-isomorphic. -/
theorem isEmpty_divFree_M0Equiv_of_ne [IsAlgClosed K] (hn : 2 ≤ n) {i j : ℕ} (hij : i ≠ j) :
    IsEmpty (divFreeWnSubmodule K n i ≃ₗ⁅K,M0Subalgebra K n⁆ divFreeWnSubmodule K n j) := by
  rw [← not_nonempty_iff, nonempty_M0Equiv_iff_nonempty_slEquiv]
  have := isIrreducible_gl_divFreeWnSubmodule (K := K) hn i
  have := isIrreducible_gl_divFreeWnSubmodule (K := K) hn j
  rw [nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector
    (isGlHighestWeightVector_divFreeMaxVec hn i) (isGlHighestWeightVector_divFreeMaxVec hn j)]
  rintro ⟨c, hc⟩
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have : 0 = n - 1 := Fin.mk.inj h
    omega
  have h0 := hc ⟨0, by omega⟩
  have hlast := hc ⟨n - 1, by omega⟩
  simp only [divFreeWeight, ↓reduceIte, h0n, Ne.symm h0n, sub_zero, zero_sub] at h0 hlast
  have hc0 : c = 0 := by linear_combination hlast
  rw [hc0, add_zero] at h0
  have heq : i + 1 = j + 1 := Nat.cast_injective h0
  exact hij (by omega)

/-- **Proposition 2 (part 2)** (lines 463–465): for $i \ne j$, the $\mathfrak{sl}_n(K)$-modules
$N_i$ and $N_j$ are non-isomorphic. -/
theorem isEmpty_eulerMult_M0Equiv_of_ne [IsAlgClosed K] (hn : 2 ≤ n) {i j : ℕ} (hij : i ≠ j) :
    IsEmpty (eulerMultWnSubmodule K n i ≃ₗ⁅K,M0Subalgebra K n⁆ eulerMultWnSubmodule K n j) := by
  rw [← not_nonempty_iff, nonempty_M0Equiv_iff_nonempty_slEquiv]
  have := isIrreducible_gl_eulerMultWnSubmodule (K := K) hn i
  have := isIrreducible_gl_eulerMultWnSubmodule (K := K) hn j
  rw [nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector
    (isGlHighestWeightVector_eulerMaxVec hn i) (isGlHighestWeightVector_eulerMaxVec hn j)]
  rintro ⟨c, hc⟩
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have : 0 = n - 1 := Fin.mk.inj h
    omega
  have h0 := hc ⟨0, by omega⟩
  have hlast := hc ⟨n - 1, by omega⟩
  simp only [eulerWeight, ↓reduceIte, Ne.symm h0n, zero_add] at h0 hlast
  rw [hlast, add_zero] at h0
  exact hij (Nat.cast_injective h0)

/-- **Proposition 2 (part 3)** (lines 463–465): the $\mathfrak{sl}_n(K)$-modules $M_i$ and $N_j$
are isomorphic if and only if $n = 2$ and $j = i + 2$. -/
theorem nonempty_divFree_M0Equiv_eulerMult_iff [IsAlgClosed K] (hn : 2 ≤ n) (i j : ℕ) :
    Nonempty (divFreeWnSubmodule K n i ≃ₗ⁅K,M0Subalgebra K n⁆ eulerMultWnSubmodule K n j) ↔
      n = 2 ∧ j = i + 2 := by
  rw [nonempty_M0Equiv_iff_nonempty_slEquiv]
  have := isIrreducible_gl_divFreeWnSubmodule (K := K) hn i
  have := isIrreducible_gl_eulerMultWnSubmodule (K := K) hn j
  rw [nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector
    (isGlHighestWeightVector_divFreeMaxVec hn i) (isGlHighestWeightVector_eulerMaxVec hn j)]
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have : 0 = n - 1 := Fin.mk.inj h
    omega
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc ⟨0, by omega⟩
    have hlast := hc ⟨n - 1, by omega⟩
    simp only [divFreeWeight, eulerWeight, ↓reduceIte, h0n, Ne.symm h0n, sub_zero, zero_sub]
      at h0 hlast
    have hc1 : c = 1 := by linear_combination hlast
    rw [hc1] at h0
    have hj : j = i + 2 := by
      have hcast : ((i + 2 : ℕ) : K) = (j : K) := by
        push_cast at h0 ⊢
        linear_combination h0
      exact (Nat.cast_injective hcast).symm
    have hn2 : n = 2 := by
      by_contra hne
      have hlt : 1 < n - 1 := by omega
      have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h
        have : 1 = 0 := Fin.mk.inj h
        omega
      have h1last : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h
        have : 1 = n - 1 := Fin.mk.inj h
        omega
      have hmid := hc ⟨1, by omega⟩
      simp only [divFreeWeight, eulerWeight, h10, h1last, ↓reduceIte, sub_self, zero_add] at hmid
      rw [hc1] at hmid
      exact one_ne_zero hmid
    exact ⟨hn2, hj⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨1, fun α => ?_⟩
    fin_cases α
    · simp [divFreeWeight, eulerWeight]
      ring
    · simp [divFreeWeight, eulerWeight]

/-- **Proposition 2 (part 4)** (lines 463–465): as $W_n^{[0]} \simeq \mathfrak{gl}_n(K)$-modules,
$M_i$ and $N_j$ are non-isomorphic for all $n \ge 2$ and all $i, j \ge 0$ (in particular, $M_i$
and $N_{i+2}$ are non-isomorphic over $\mathfrak{gl}_2(K)$ even though they are isomorphic over
$\mathfrak{sl}_2(K)$). -/
theorem isEmpty_divFree_W0Equiv_eulerMult [IsAlgClosed K] (hn : 2 ≤ n) (i j : ℕ) :
    IsEmpty (divFreeWnSubmodule K n i ≃ₗ⁅K,W0Subalgebra K n⁆ eulerMultWnSubmodule K n j) := by
  refine ⟨fun e => ?_⟩
  have hM0 : Nonempty (divFreeWnSubmodule K n i ≃ₗ⁅K,M0Subalgebra K n⁆
      eulerMultWnSubmodule K n j) :=
    ⟨{ e.toLinearEquiv with
       map_lie' := fun {D} {x} => e.map_lie (D : W0Subalgebra K n) x }⟩
  have ⟨_, hj⟩ := (nonempty_divFree_M0Equiv_eulerMult_iff hn i j).mp hM0
  let v : divFreeWnSubmodule K n i :=
    ⟨divFreeMaxVec K hn i, divFreeMaxVec_mem_divFreeWnSubmodule hn i⟩
  let E : W0Subalgebra K n := ⟨euler K n, mem_W0Subalgebra_iff.mpr euler_mem_homComp_zero⟩
  have hv_lie : ⁅E, v⁆ = (i : K) • v := by
    apply Subtype.ext
    change ⁅euler K n, divFreeMaxVec K hn i⁆ = (i : K) • divFreeMaxVec K hn i
    simpa using lie_euler_of_mem_homComp (K := K) (j := (i : ℤ)) (divFreeMaxVec_mem_homComp hn i)
  have hev_lie : ⁅E, e v⁆ = (j : K) • e v := by
    apply Subtype.ext
    change ⁅euler K n, (e v).1⁆ = (j : K) • (e v).1
    have hmem : (e v).1 ∈ homComp K n (j : ℤ) :=
      mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp j (e v).2)
    simpa using lie_euler_of_mem_homComp (K := K) (j := (j : ℤ)) hmem
  have hmap : e ⁅E, v⁆ = ⁅E, e v⁆ := e.map_lie E v
  have heq : (i : K) • e v = (j : K) • e v := by
    rw [← map_smul, ← hv_lie, hmap, hev_lie]
  have hev_ne : e v ≠ 0 := by
    intro h0
    have hv0 : v = 0 := e.injective (h0.trans (map_zero e).symm)
    exact divFreeMaxVec_ne_zero hn i (congrArg Subtype.val hv0)
  have hsub : ((i : K) - (j : K)) • e v = 0 := by
    rw [sub_smul, heq, sub_self]
  have hij : (i : K) = (j : K) := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hev_ne)
  have hij' : i = j := Nat.cast_injective hij
  omega

/-- $M_i$ and $M_j$ ($i \ne j$) are also non-isomorphic as $W_n^{[0]}$-modules. -/
theorem isEmpty_divFree_W0Equiv_of_ne [IsAlgClosed K] (hn : 2 ≤ n) {i j : ℕ} (hij : i ≠ j) :
    IsEmpty (divFreeWnSubmodule K n i ≃ₗ⁅K,W0Subalgebra K n⁆ divFreeWnSubmodule K n j) := by
  refine ⟨fun e => (isEmpty_divFree_M0Equiv_of_ne (K := K) hn hij).false ?_⟩
  exact { e.toLinearEquiv with map_lie' := fun {D} {x} => e.map_lie (D : W0Subalgebra K n) x }

/-- $N_i$ and $N_j$ ($i \ne j$) are also non-isomorphic as $W_n^{[0]}$-modules. -/
theorem isEmpty_eulerMult_W0Equiv_of_ne [IsAlgClosed K] (hn : 2 ≤ n) {i j : ℕ} (hij : i ≠ j) :
    IsEmpty (eulerMultWnSubmodule K n i ≃ₗ⁅K,W0Subalgebra K n⁆ eulerMultWnSubmodule K n j) := by
  refine ⟨fun e => (isEmpty_eulerMult_M0Equiv_of_ne (K := K) hn hij).false ?_⟩
  exact { e.toLinearEquiv with map_lie' := fun {D} {x} => e.map_lie (D : W0Subalgebra K n) x }

/-- $M_m$ and $N_m$ are non-isomorphic as $W_n^{[0]}$-submodules of $W_n^{[m]}$. -/
theorem isEmpty_divFreeSubmodule_W0Equiv_eulerMultSubmodule [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ) :
    IsEmpty (divFreeSubmodule K n m ≃ₗ⁅K,W0Subalgebra K n⁆ eulerMultSubmodule K n m) := by
  refine ⟨fun e => (isEmpty_divFree_W0Equiv_eulerMult (K := K) hn m m).false ?_⟩
  exact (divFreeSubmoduleEquiv K n m).symm.trans (e.trans (eulerMultSubmoduleEquiv K n m))

/-! ### Part D: Submodule Classification of $W_n^{[m]}$ -/

/-- Every $W_n^{[0]}$-submodule $S \le W_n^{[m]}$ ($m \ge 0$, $n \ge 2$) is one of
$0$, $M_m$, $N_m$, or $W_n^{[m]}$. -/
theorem eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp [IsAlgClosed K] (hn : 2 ≤ n) (m : ℕ)
    {S : LieSubmodule K (W0Subalgebra K n) (Wn K n)}
    (hS : S ≤ homCompLieSubmodule K n (m : ℤ)) :
    S = ⊥ ∨ S = divFreeWnSubmodule K n m ∨ S = eulerMultWnSubmodule K n m ∨
      S = homCompLieSubmodule K n (m : ℤ) := by
  let S' : LieSubmodule K (W0Subalgebra K n) (homCompLieSubmodule K n (m : ℤ)) :=
    { carrier := {D : homCompLieSubmodule K n (m : ℤ) | D.1 ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := fun ha hb => S.add_mem ha hb
      smul_mem' := fun c _ ha => S.smul_mem c ha
      lie_mem := fun {_ _} hx => S.lie_mem hx }
  rcases eq_bot_or_eq_or_eq_or_top_of_isCompl_isIrreducible
      (isCompl_divFree_eulerMult (K := K) hn m)
      (isIrreducible_divFreeSubmodule (K := K) hn m)
      (isIrreducible_eulerMultSubmodule (K := K) hn m)
      (isEmpty_divFreeSubmodule_W0Equiv_eulerMultSubmodule (K := K) hn m) S' with
    h0 | hM | hN | htop
  · left
    ext D
    simp only [LieSubmodule.mem_bot]
    constructor
    · intro hD
      have hmem : (⟨D, hS hD⟩ : homCompLieSubmodule K n (m : ℤ)) ∈ S' := hD
      rw [h0, LieSubmodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    · rintro rfl
      exact S.zero_mem
  · right; left
    ext D
    rw [mem_divFreeWnSubmodule_iff]
    constructor
    · intro hD
      have hmem : (⟨D, hS hD⟩ : homCompLieSubmodule K n (m : ℤ)) ∈ S' := hD
      rw [hM, mem_divFreeSubmodule_iff] at hmem
      exact ⟨mem_homCompLieSubmodule_iff.mp (hS hD), hmem⟩
    · rintro ⟨hD1, hD2⟩
      have hmem : (⟨D, mem_homCompLieSubmodule_iff.mpr hD1⟩ :
          homCompLieSubmodule K n (m : ℤ)) ∈ divFreeSubmodule K n m :=
        mem_divFreeSubmodule_iff.mpr hD2
      rw [← hM] at hmem
      exact hmem
  · right; right; left
    ext D
    constructor
    · intro hD
      have hmem : (⟨D, hS hD⟩ : homCompLieSubmodule K n (m : ℤ)) ∈ S' := hD
      rw [hN, mem_eulerMultSubmodule_iff] at hmem
      exact mem_eulerMultWnSubmodule_iff.mpr hmem
    · intro hD
      have hmem : (⟨D, eulerMultWnSubmodule_le_homComp m hD⟩ : homCompLieSubmodule K n (m : ℤ)) ∈
          eulerMultSubmodule K n m :=
        mem_eulerMultSubmodule_iff.mpr (mem_eulerMultWnSubmodule_iff.mp hD)
      rw [← hN] at hmem
      exact hmem
  · right; right; right
    ext D
    constructor
    · exact fun hD => hS hD
    · intro hD
      have hmem : (⟨D, hD⟩ : homCompLieSubmodule K n (m : ℤ)) ∈ S' := by
        rw [htop]
        exact LieSubmodule.mem_top _
      exact hmem

end Theorem1Proof

end

end Papers.arxiv_2505_21709
