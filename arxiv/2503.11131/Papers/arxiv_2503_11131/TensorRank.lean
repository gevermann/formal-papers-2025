module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.InformationTheory.Coding.TensorProduct
public import Papers.arxiv_2503_11131.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor Codes, Support Overlap, and Rank-1 Testing (`arXiv:2503.11131`, Sections 2.2 & 3)

This module formalizes the linear-algebraic and coding-theoretic engine of `arXiv:2503.11131`:

- **Observation `mult:dist`** (`main.tex:202-214`): multiplicativity of minimum Hamming distance
  under tensor product of subspaces `matrixTensorCode U V`, bridging directly to
  `Coding.tensorProductCode` (`PaperLib.InformationTheory.Coding.TensorProduct`).
- **Observation `tensoring`** (`main.tex:216-220`): iterated `t`-fold tensor power
  `tensorPowCode U t` on `Fin (n ^ t) → F`, its minimum distance `‖U ^ ⊗t‖₀ = ‖U‖₀ ^ t`, and
  preservation of the distinguished-coordinate property (`xₙ = 1`).
- **Fact `lem:overlap`** (`main.tex:249-260`, Fact 2.7 of Austrin–Khot 2014): two linearly
  independent vectors `x, y ∈ U ⊆ F ^ n` satisfy
  `|supp(x) ∪ supp(y)| ≥ (1 + 1 / |F|) * ‖U‖₀`, together with the counterexample
  `not_overlap_literal_ambient` documenting the missing `x, y ∈ U` hypothesis in the literal
  printed statement at `main.tex:250`.
- **Lemma `rk2hw`** (`main.tex:239-247`): every matrix `M ∈ U ⊗ U` of rank at least `2` has
  Hamming weight at least `(1 + 1 / |F|) * ‖U‖₀ ^ 2`.
- **Lemma `rk1test`** (`main.tex:298-316`): rank-1 testing via Hamming weight of `C * X * Cᵀ` for
  the generator matrix `C` of an `ε`-balanced code.
- **Symmetric rank-1 factorization** (`symmetric_rank_one_eq_smul_vecMulVec`): every symmetric
  rank-1 matrix `X` over any field `F` has the form `α • (x xᵀ)` with `α ≠ 0` and `x ≠ 0`.
-/

public section

namespace Papers.arxiv_2503_11131

open Finset Matrix Submodule

/-! ### Tensor product of subspaces (Observations `mult:dist` & `tensoring`, `main.tex:197-220`) -/

/-- The matrix tensor product `U ⊗ V ⊆ F ^ (n × m)` of two subspaces `U ⊆ F ^ n` and `V ⊆ F ^ m`:
matrices whose every row lies in `V` and every column lies in `U` (`main.tex:197`). -/
def matrixTensorCode {F : Type*} [Semiring F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    Submodule F (Matrix (Fin n) (Fin m) F) where
  carrier := {M | (∀ i : Fin n, M i ∈ V) ∧ (∀ j : Fin m, M.col j ∈ U)}
  add_mem' {_ _} hM hN :=
    ⟨fun i => V.add_mem (hM.1 i) (hN.1 i), fun j => U.add_mem (hM.2 j) (hN.2 j)⟩
  zero_mem' := ⟨fun _ => V.zero_mem, fun _ => U.zero_mem⟩
  smul_mem' c {_} hM :=
    ⟨fun i => V.smul_mem c (hM.1 i), fun j => U.smul_mem c (hM.2 j)⟩

/-- Membership characterization of `matrixTensorCode U V`. -/
theorem mem_matrixTensorCode_iff {F : Type*} [Semiring F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ matrixTensorCode U V ↔ (∀ i : Fin n, M i ∈ V) ∧ (∀ j : Fin m, M.col j ∈ U) := by
  rfl

/-- An outer product `u vᵀ` with `u ∈ U` and `v ∈ V` lies in `matrixTensorCode U V`. -/
theorem vecMulVec_mem_matrixTensorCode {F : Type*} [CommSemiring F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {u : Fin n → F} {v : Fin m → F} (hu : u ∈ U) (hv : v ∈ V) :
    Matrix.vecMulVec u v ∈ matrixTensorCode U V := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hrow : Matrix.vecMulVec u v i = u i • v := funext fun j => rfl
    rw [hrow]
    exact V.smul_mem (u i) hv
  · have hcol : (Matrix.vecMulVec u v).col j = v j • u :=
      funext fun i => mul_comm (u i) (v j)
    rw [hcol]
    exact U.smul_mem (v j) hu

/-- Over a field, `M ∈ matrixTensorCode U V` iff its uncurried word lies in
`Coding.tensorProductCode U V` (`PaperLib.InformationTheory.Coding.TensorProduct`). -/
theorem mem_matrixTensorCode_iff_mem_tensorProductCode {F : Type*} [Field F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ matrixTensorCode U V ↔
      (fun p : Fin n × Fin m => M p.1 p.2) ∈ Coding.tensorProductCode U V := by
  rw [Coding.mem_tensorProductCode_iff, mem_matrixTensorCode_iff]
  rfl

/-- **Observation `mult:dist` (`main.tex:202-214`)**: for subspaces `U ⊆ F ^ n` and `V ⊆ F ^ m`,
the minimum Hamming distance of `U ⊗ V` is `‖U‖₀ * ‖V‖₀`. -/
theorem hammingMinDist_matrixTensorCode {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    Set.hammingMinDist
        ((fun M : Matrix (Fin n) (Fin m) F => fun p : Fin n × Fin m => M p.1 p.2) ''
          (matrixTensorCode U V : Set (Matrix (Fin n) (Fin m) F))) =
      Set.hammingMinDist (U : Set (Fin n → F)) * Set.hammingMinDist (V : Set (Fin m → F)) := by
  have himg :
      ((fun M : Matrix (Fin n) (Fin m) F => fun p : Fin n × Fin m => M p.1 p.2) ''
          (matrixTensorCode U V : Set (Matrix (Fin n) (Fin m) F))) =
        (Coding.tensorProductCode U V : Set (Fin n × Fin m → F)) := by
    ext w
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact mem_matrixTensorCode_iff_mem_tensorProductCode.1 hM
    · intro hw
      refine ⟨Matrix.of fun i j => w (i, j), ?_, rfl⟩
      exact mem_matrixTensorCode_iff_mem_tensorProductCode.2 hw
  rw [himg]
  by_cases hU : U = ⊥
  · subst hU
    simp [Set.hammingMinDist_eq_zero_of_subsingleton]
  · by_cases hV : V = ⊥
    · subst hV
      simp [Set.hammingMinDist_eq_zero_of_subsingleton]
    · exact Coding.hammingMinDist_tensorProductCode hU hV

/-- Kronecker product of two vectors `x : Fin n → F` and `y : Fin m → F` flattened onto
`Fin (n * m)` via `finProdFinEquiv`. -/
@[expose] def kronVec {F : Type*} [Mul F] {n m : ℕ} (x : Fin n → F) (y : Fin m → F) :
    Fin (n * m) → F :=
  fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2

/-- Coordinate projection of `kronVec`. -/
theorem kronVec_apply {F : Type*} [Mul F] {n m : ℕ} (x : Fin n → F) (y : Fin m → F)
    (k : Fin (n * m)) :
    kronVec x y k = x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2 := by
  rfl

/-- The Hamming norm of a Kronecker product is the product of Hamming norms. -/
theorem hammingNorm_kronVec {F : Type*} [Semiring F] [NoZeroDivisors F] [DecidableEq F]
    {n m : ℕ} (x : Fin n → F) (y : Fin m → F) :
    hammingNorm (kronVec x y) = hammingNorm x * hammingNorm y := by
  have heq : hammingNorm (kronVec x y) = hammingNorm (Coding.pureTensorCodeword x y) := by
    simp only [hammingNorm]
    refine Finset.card_bij (fun k _ => finProdFinEquiv.symm k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [kronVec, Coding.pureTensorCodeword_apply] using hk.2
    · intro k₁ _ k₂ _ h
      exact finProdFinEquiv.symm.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [kronVec, Coding.pureTensorCodeword_apply, finProdFinEquiv.symm_apply_apply]
        using hp.2
  rw [heq, Coding.hammingNorm_pureTensorCodeword]

/-- Flattened tensor product of two linear codes `U ⊆ F ^ n` and `V ⊆ F ^ m` on `Fin (n * m)`. -/
def flatTensorCode {F : Type*} [CommSemiring F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    Submodule F (Fin (n * m) → F) :=
  (Coding.tensorProductCode U V).map (LinearMap.funLeft F F finProdFinEquiv.symm)

/-- A Kronecker product `kronVec x y` of codewords lies in `flatTensorCode U V`. -/
theorem kronVec_mem_flatTensorCode {F : Type*} [CommSemiring F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {x : Fin n → F} {y : Fin m → F} (hx : x ∈ U) (hy : y ∈ V) :
    kronVec x y ∈ flatTensorCode U V := by
  refine Submodule.mem_map.2 ⟨Coding.pureTensorCodeword x y,
    Coding.pureTensorCodeword_mem_tensorProductCode hx hy, ?_⟩
  ext k
  exact Coding.pureTensorCodeword_apply x y (finProdFinEquiv.symm k)

/-- Minimum Hamming distance of `flatTensorCode U V` equals `‖U‖₀ * ‖V‖₀`. -/
theorem hammingMinDist_flatTensorCode {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    Set.hammingMinDist (flatTensorCode U V : Set (Fin (n * m) → F)) =
      Set.hammingMinDist (U : Set (Fin n → F)) * Set.hammingMinDist (V : Set (Fin m → F)) := by
  have himg : (flatTensorCode U V : Set (Fin (n * m) → F)) =
      (fun w : Fin n × Fin m → F => w ∘ finProdFinEquiv.symm) ''
        (Coding.tensorProductCode U V : Set (Fin n × Fin m → F)) := by
    ext z
    simp only [flatTensorCode, SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
    rfl
  rw [himg, Set.hammingMinDist_image]
  · by_cases hU : U = ⊥
    · subst hU; simp [Set.hammingMinDist_eq_zero_of_subsingleton]
    · by_cases hV : V = ⊥
      · subst hV; simp [Set.hammingMinDist_eq_zero_of_subsingleton]
      · exact Coding.hammingMinDist_tensorProductCode hU hV
  · intro x _ y _ _
    simp only [hammingDist]
    refine Finset.card_bij (fun k _ => finProdFinEquiv.symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ h; exact finProdFinEquiv.symm.injective h
    · intro p hp
      refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hp ⊢
      rwa [finProdFinEquiv.symm_apply_apply]

/-- `flatTensorCode U V ≠ ⊥` whenever `U ≠ ⊥` and `V ≠ ⊥`. -/
theorem flatTensorCode_ne_bot {F : Type*} [Field F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) : flatTensorCode U V ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).1 hU
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff V).1 hV
  refine (Submodule.ne_bot_iff _).2 ⟨kronVec x y, kronVec_mem_flatTensorCode hx hy, ?_⟩
  intro h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  have hval := congrFun h0 (finProdFinEquiv (i, j))
  simp only [kronVec, Equiv.symm_apply_apply, Pi.zero_apply] at hval
  exact mul_ne_zero hi hj hval

/-- Equation lemma for `flatTensorCode`. -/
theorem flatTensorCode_eq {F : Type*} [CommSemiring F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    flatTensorCode U V =
      (Coding.tensorProductCode U V).map (LinearMap.funLeft F F finProdFinEquiv.symm) := by
  rfl

/-- Iterated `t`-fold tensor power `U ^ ⊗t ⊆ F ^ (n ^ t)` (`main.tex:216-220`). -/
def tensorPowCode {F : Type*} [CommSemiring F] {n : ℕ}
    (U : Submodule F (Fin n → F)) : (t : ℕ) → Submodule F (Fin (n ^ t) → F)
  | 0 => ⊤
  | t + 1 =>
    (flatTensorCode (tensorPowCode U t) U).map
      (LinearMap.funLeft F F (finCongr (pow_succ n t)))

/-- Equation lemma for `tensorPowCode U 0`. -/
theorem tensorPowCode_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (U : Submodule F (Fin n → F)) : tensorPowCode U 0 = ⊤ := by rfl

/-- Equation lemma for `tensorPowCode U (t + 1)`. -/
theorem tensorPowCode_succ {F : Type*} [CommSemiring F] {n : ℕ}
    (U : Submodule F (Fin n → F)) (t : ℕ) :
    tensorPowCode U (t + 1) =
      (flatTensorCode (tensorPowCode U t) U).map
        (LinearMap.funLeft F F (finCongr (pow_succ n t))) := by rfl

/-- Iterated `t`-fold Kronecker power `x ^ ⊗t : Fin (n ^ t) → F`. -/
def kronPowVec {F : Type*} [Monoid F] {n : ℕ} (x : Fin n → F) : (t : ℕ) → Fin (n ^ t) → F
  | 0 => fun _ => 1
  | t + 1 => fun k => kronVec (kronPowVec x t) x (finCongr (pow_succ n t) k)

/-- `kronPowVec x t ∈ tensorPowCode U t` whenever `x ∈ U`. -/
theorem kronPowVec_mem_tensorPowCode {F : Type*} [CommSemiring F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {x : Fin n → F} (hx : x ∈ U) :
    ∀ t : ℕ, kronPowVec x t ∈ tensorPowCode U t
  | 0 => Submodule.mem_top
  | t + 1 => Submodule.mem_map.2
      ⟨kronVec (kronPowVec x t) x,
        kronVec_mem_flatTensorCode (kronPowVec_mem_tensorPowCode hx t) hx, rfl⟩

/-- The Hamming norm of `kronPowVec x t` is `(hammingNorm x) ^ t`. -/
theorem hammingNorm_kronPowVec {F : Type*} [Semiring F] [NoZeroDivisors F] [Nontrivial F]
    [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    ∀ t : ℕ, hammingNorm (kronPowVec x t) = (hammingNorm x) ^ t
  | 0 => by
    conv_rhs => rw [pow_zero]
    simp only [hammingNorm, kronPowVec, ne_eq, one_ne_zero, not_false_eq_true,
      Finset.filter_true, Finset.card_univ, Fintype.card_fin, pow_zero]
  | t + 1 => by
    have heq : hammingNorm (kronPowVec x (t + 1)) = hammingNorm (kronVec (kronPowVec x t) x) := by
      simp only [hammingNorm]
      refine Finset.card_bij (fun k _ => finCongr (pow_succ n t) k) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, hk.2⟩
      · intro k₁ _ k₂ _ h; exact (finCongr (pow_succ n t)).injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨(finCongr (pow_succ n t)).symm p, ?_, (finCongr (pow_succ n t)).apply_symm_apply p⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [kronPowVec, (finCongr (pow_succ n t)).apply_symm_apply] using hp.2
    rw [heq, hammingNorm_kronVec, hammingNorm_kronPowVec x t, pow_succ]

/-- The last coordinate of `kronPowVec x t` equals `(x (Fin.last _)) ^ t` (preserving the
distinguished-coordinate property `xₙ = 1` under tensoring, `main.tex:470`). -/
theorem kronPowVec_last {F : Type*} [CommMonoid F] {n : ℕ} (hn : 0 < n) (x : Fin n → F) :
    ∀ t : ℕ,
      kronPowVec x t ⟨n ^ t - 1, Nat.sub_lt (pow_pos hn t) Nat.one_pos⟩ =
        (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ t
  | 0 => by simp [kronPowVec]
  | t + 1 => by
    have hpt : 0 < n ^ t := pow_pos hn t
    have hlast :
        finProdFinEquiv.symm (finCongr (pow_succ n t)
          ⟨n ^ (t + 1) - 1, Nat.sub_lt (pow_pos hn (t + 1)) Nat.one_pos⟩) =
        (⟨n ^ t - 1, Nat.sub_lt hpt Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
      apply finProdFinEquiv.injective
      rw [finProdFinEquiv.apply_symm_apply]
      apply Fin.ext
      change n ^ (t + 1) - 1 = (n - 1) + n * (n ^ t - 1)
      have hmul : (n - 1) + n * (n ^ t - 1) = n ^ t * n - 1 := by
        zify [Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt hpt),
          Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt hn),
          Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt (mul_pos hpt hn))]
        ring
      rw [hmul, pow_succ]
    change kronVec (kronPowVec x t) x (finCongr (pow_succ n t)
      ⟨n ^ (t + 1) - 1, Nat.sub_lt (pow_pos hn (t + 1)) Nat.one_pos⟩) = _
    rw [kronVec, hlast, kronPowVec_last hn x t, pow_succ]

/-- `tensorPowCode U t ≠ ⊥` whenever `U ≠ ⊥`. -/
theorem tensorPowCode_ne_bot {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} (hU : U ≠ ⊥) : ∀ t : ℕ, tensorPowCode U t ≠ ⊥
  | 0 => by
    refine (Submodule.ne_bot_iff _).2 ⟨fun _ => 1, Submodule.mem_top, fun h => ?_⟩
    have := congrFun h ⟨0, by simp⟩
    exact one_ne_zero this
  | t + 1 => by
    have hprev := flatTensorCode_ne_bot (tensorPowCode_ne_bot hU t) hU
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hprev
    refine (Submodule.ne_bot_iff _).2
      ⟨LinearMap.funLeft F F (finCongr (pow_succ n t)) w, Submodule.mem_map_of_mem hw, ?_⟩
    intro h0
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hw0
    have hval := congrFun h0 ((finCongr (pow_succ n t)).symm p)
    change w (finCongr (pow_succ n t) ((finCongr (pow_succ n t)).symm p)) = 0 at hval
    rw [(finCongr (pow_succ n t)).apply_symm_apply] at hval
    exact hp hval

/-- **Observation `tensoring` (`main.tex:216-220`)**: for any subspace `U ⊆ F ^ n` and `t : ℕ`,
`‖U ^ ⊗t‖₀ = ‖U‖₀ ^ t`. -/
theorem hammingMinDist_tensorPowCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (U : Submodule F (Fin n → F)) :
    ∀ t : ℕ,
      Set.hammingMinDist (tensorPowCode U t : Set (Fin (n ^ t) → F)) =
        (Set.hammingMinDist (U : Set (Fin n → F))) ^ t
  | 0 => by
    conv_rhs => rw [pow_zero]
    have hne : (tensorPowCode U 0 : Submodule F (Fin (n ^ 0) → F)) ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨fun _ => 1, Submodule.mem_top, fun h => ?_⟩
      exact one_ne_zero (congrFun h ⟨0, by simp⟩)
    apply le_antisymm
    · have h1 := Set.hammingMinDist_le_hammingNorm
        (C := (tensorPowCode U 0 : Set (Fin (n ^ 0) → F)))
        (Submodule.zero_mem _) (Submodule.mem_top (x := fun _ : Fin (n ^ 0) => (1 : F)))
        (fun h => one_ne_zero (congrFun h ⟨0, by simp⟩))
      have hw : hammingNorm (fun _ : Fin (n ^ 0) => (1 : F)) = 1 := by
        simpa [kronPowVec] using hammingNorm_kronPowVec (F := F) (fun _ : Fin n => (1 : F)) 0
      omega
    · refine (Set.le_hammingMinDist_iff_hammingNorm
        (E := (tensorPowCode U 0).toAddSubgroup)
        (fun h => hne (Submodule.toAddSubgroup_injective h))).2 fun x _ hx0 => ?_
      exact hammingNorm_pos_iff.2 hx0
  | t + 1 => by
    have himg : (tensorPowCode U (t + 1) : Set (Fin (n ^ (t + 1)) → F)) =
        (fun w : Fin (n ^ t * n) → F => w ∘ finCongr (pow_succ n t)) ''
          (flatTensorCode (tensorPowCode U t) U : Set (Fin (n ^ t * n) → F)) := by
      ext z
      simp only [tensorPowCode, SetLike.mem_coe, Submodule.mem_map, Set.mem_image]
      rfl
    rw [himg, Set.hammingMinDist_image]
    · rw [hammingMinDist_flatTensorCode, hammingMinDist_tensorPowCode U t, pow_succ]
    · intro x _ y _ _
      simp only [hammingDist]
      refine Finset.card_bij (fun k _ => finCongr (pow_succ n t) k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ h; exact (finCongr (pow_succ n t)).injective h
      · intro p hp
        refine ⟨(finCongr (pow_succ n t)).symm p, ?_, (finCongr (pow_succ n t)).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hp ⊢
        rwa [(finCongr (pow_succ n t)).apply_symm_apply]

/-! ### Support overlap bound (Fact `lem:overlap`, `main.tex:249-260`) -/

/-- The support of a vector `x : Fin n → F` as a `Finset (Fin n)`. -/
def vecSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- The cardinality of `vecSupport x` is `hammingNorm x`. -/
theorem card_vecSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    (vecSupport x).card = hammingNorm x := by
  rfl

/-- **Fact `lem:overlap` (`main.tex:249-260`, Fact 2.7 of Austrin–Khot 2014)**, integer form:
for any subspace `U ⊆ F ^ n` over a finite field `F` of size `q` with minimum weight bound `d`,
any two linearly independent vectors `x, y ∈ U` satisfy
`(q + 1) * d ≤ q * |supp(x) ∪ supp(y)|`. -/
theorem mul_card_union_vecSupport_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {d : ℕ}
    (hd : ∀ u ∈ U, u ≠ 0 → d ≤ hammingNorm u)
    {x y : Fin n → F} (hx : x ∈ U) (hy : y ∈ U)
    (hli : LinearIndependent F ![x, y]) :
    (Fintype.card F + 1) * d ≤ Fintype.card F * (vecSupport x ∪ vecSupport y).card := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hx0 : x ≠ 0 := hli.ne_zero (0 : Fin 2)
  have hy0 : y ≠ 0 := hli.ne_zero (1 : Fin 2)
  set Sx := vecSupport x
  set Sy := vecSupport y
  set B := Sx ∩ Sy
  set A := (Sx ∪ Sy) \ B
  have hdisj : Disjoint A B := disjoint_sdiff_self_left
  have hunion : A ∪ B = Sx ∪ Sy := Finset.sdiff_union_of_subset Finset.inter_subset_union
  have hcard_union : (Sx ∪ Sy).card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Step 1: m + 2 m' = |Sx| + |Sy| ≥ 2 d
  have h1 : 2 * d ≤ A.card + 2 * B.card := by
    have hsum := Finset.card_union_add_card_inter Sx Sy
    have hdx : d ≤ Sx.card := by rw [card_vecSupport]; exact hd x hx hx0
    have hdy : d ≤ Sy.card := by rw [card_vecSupport]; exact hd y hy hy0
    have hB : B.card = (Sx ∩ Sy).card := rfl
    omega
  -- Step 2: pigeonhole over nonzero ratios λ ∈ Fˣ
  set Fnz : Finset F := Finset.univ.filter fun c : F => c ≠ 0
  have hFnz_card : Fnz.card = q - 1 := by
    have hcompl : Fnz = Finset.univ.erase (0 : F) := by
      ext c; simp [Fnz, Finset.mem_erase]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hFnz_ne : Fnz.Nonempty := Finset.card_pos.1 (by omega)
  have hsum_ratios : ∑ c ∈ Fnz, (B.filter fun i => x i = c * y i).card = B.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Fnz, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        have hxi : x i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi).1).2
        have hyi : y i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2
        exact ⟨x i / y i, div_ne_zero hxi hyi, hi, (div_mul_cancel₀ (x i) hyi).symm⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hyi : y i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1
        (Finset.mem_filter.1 hi₁).1).2).2
      have h1' := (Finset.mem_filter.1 hi₁).2
      have h2' := (Finset.mem_filter.1 hi₂).2
      exact hne (mul_right_cancel₀ hyi (h1'.symm.trans h2'))
  -- Choose λ ∈ Fnz maximizing the cancellation count c_λ
  obtain ⟨c, hcFnz, hcmax⟩ :=
    Finset.exists_max_image Fnz (fun c => (B.filter fun i => x i = c * y i).card) hFnz_ne
  set k := (B.filter fun i => x i = c * y i).card
  have hkc : B.card ≤ (q - 1) * k := by
    calc B.card = ∑ a ∈ Fnz, (B.filter fun i => x i = a * y i).card := hsum_ratios.symm
      _ ≤ ∑ _a ∈ Fnz, k := Finset.sum_le_sum fun a ha => hcmax a ha
      _ = Fnz.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q - 1) * k := by rw [hFnz_card]
  -- Step 3: x - c • y ∈ U \ {0} has weight ≤ |Sx ∪ Sy| - k
  have hsub_ne : x - c • y ≠ 0 := by
    intro h0
    have hcomb : (1 : F) • ![x, y] 0 + (-c) • ![x, y] 1 = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, ← sub_eq_add_neg]
      exact h0
    have hli0 := (Fintype.linearIndependent_iff.1 hli) ![1, -c] (by
      simpa [Fin.sum_univ_two] using hcomb) 0
    exact one_ne_zero hli0
  have hsub_mem : x - c • y ∈ U := U.sub_mem hx (U.smul_mem c hy)
  have hsub_supp : vecSupport (x - c • y) ⊆ (Sx ∪ Sy) \ (B.filter fun i => x i = c * y i) := by
    intro i hi
    simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · by_contra hnot
      simp only [Finset.mem_union, Sx, Sy, vecSupport, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_not] at hnot
      exact hi (by simp [hnot.1, hnot.2])
    · intro hcancel
      exact hi (sub_eq_zero.2 (Finset.mem_filter.1 hcancel).2)
  have hsub_le : d ≤ (Sx ∪ Sy).card - k := by
    have hd_sub : d ≤ (vecSupport (x - c • y)).card := by
      rw [card_vecSupport]; exact hd _ hsub_mem hsub_ne
    have hcard_le := Finset.card_le_card hsub_supp
    have hfilt_sub : B.filter (fun i => x i = c * y i) ⊆ Sx ∪ Sy :=
      (Finset.filter_subset _ _).trans Finset.inter_subset_union
    rw [Finset.card_sdiff_of_subset hfilt_sub] at hcard_le
    exact hd_sub.trans hcard_le
  -- Combine: (q - 1) * d ≤ (q - 1) * (A.card + B.card) - B.card and 2 * d ≤ A.card + 2 * B.card
  have hkle : k ≤ (Sx ∪ Sy).card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_union)
  have h2 : (q - 1) * d + B.card ≤ (q - 1) * (A.card + B.card) := by
    have hm : (q - 1) * d + (q - 1) * k ≤ (q - 1) * (Sx ∪ Sy).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (q - 1) (by omega)
    rw [hcard_union] at hm
    omega
  rw [hcard_union]
  have hq1 : 1 ≤ q := by omega
  zify [hq1] at h1 h2 ⊢
  nlinarith

/-- **Fact `lem:overlap` (`main.tex:249-260`, Fact 2.7 of Austrin–Khot 2014)**, real form:
for any subspace `U ⊆ F ^ n` over a finite field `F` of size `q` and any two linearly independent
vectors `x, y ∈ U`, `|supp(x) ∪ supp(y)| ≥ (1 + 1 / q) * ‖U‖₀`. -/
theorem card_union_vecSupport_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (U : Submodule F (Fin n → F)) {x y : Fin n → F} (hx : x ∈ U) (hy : y ∈ U)
    (hli : LinearIndependent F ![x, y]) :
    (1 + 1 / (Fintype.card F : ℝ)) * (Set.hammingMinDist (U : Set (Fin n → F)) : ℝ) ≤
      ((vecSupport x ∪ vecSupport y).card : ℝ) := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hint := mul_card_union_vecSupport_ge (U := U)
    (d := Set.hammingMinDist (U : Set (Fin n → F)))
    (fun u hu hu0 => Set.hammingMinDist_le_hammingNorm U.zero_mem hu hu0) hx hy hli
  have hreal : ((Fintype.card F : ℝ) + 1) * (Set.hammingMinDist (U : Set (Fin n → F)) : ℝ) ≤
      (Fintype.card F : ℝ) * ((vecSupport x ∪ vecSupport y).card : ℝ) := by
    exact_mod_cast hint
  have hmul : (1 + 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) = (Fintype.card F : ℝ) + 1 := by
    field_simp
  nlinarith

/-- Counterexample to the literal ambient wording `x, y ∈ F ^ n` (omitting `x, y ∈ U`) printed in
Fact `lem:overlap` at `main.tex:250`: over `ZMod 2`, `U = span {1} ⊆ (ZMod 2) ^ 3` has minimum
distance `3`, while the linearly independent standard basis vectors `e₀, e₁ ∈ (ZMod 2) ^ 3` have
`|supp(e₀) ∪ supp(e₁)| = 2 < (1 + 1 / 2) * 3 = 9 / 2`. -/
theorem not_overlap_literal_ambient :
    ∃ (n : ℕ) (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (x y : Fin n → ZMod 2),
      LinearIndependent (ZMod 2) ![x, y] ∧
      ((vecSupport x ∪ vecSupport y).card : ℝ) <
        (1 + 1 / (Fintype.card (ZMod 2) : ℝ)) *
          (Set.hammingMinDist (U : Set (Fin n → ZMod 2)) : ℝ) := by
  let U : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)}
  let x : Fin 3 → ZMod 2 := Pi.single 0 1
  let y : Fin 3 → ZMod 2 := Pi.single 1 1
  refine ⟨3, U, x, y, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, x, y, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, Pi.zero_apply] at h0 h1
    fin_cases i
    · exact h0
    · exact h1
  · have hd : Set.hammingMinDist (U : Set (Fin 3 → ZMod 2)) = 3 := by
      have hne : U ≠ ⊥ := by
        refine (Submodule.ne_bot_iff U).2 ⟨fun _ => 1, Submodule.subset_span rfl, fun h => ?_⟩
        exact one_ne_zero (congrFun h 0)
      apply le_antisymm
      · exact (Set.hammingMinDist_le_hammingNorm U.zero_mem
          (Submodule.subset_span rfl) (fun h => one_ne_zero (congrFun h 0))).trans
          (by decide : hammingNorm (fun _ : Fin 3 => (1 : ZMod 2)) ≤ 3)
      · refine (Set.le_hammingMinDist_iff_hammingNorm (E := U.toAddSubgroup)
          (fun h => hne (Submodule.toAddSubgroup_injective h))).2 fun v hv hv0 => ?_
        have hvU : v ∈ U := (Submodule.mem_toAddSubgroup U).1 hv
        rw [Submodule.mem_span_singleton] at hvU
        obtain ⟨a, rfl⟩ := hvU
        have ha : a ≠ 0 := fun ha => hv0 (by simp [ha])
        have ha1 : a = 1 := by
          fin_cases a
          · exact absurd rfl ha
          · rfl
        subst ha1
        decide
    have hcard : (vecSupport x ∪ vecSupport y).card = 2 := by
      decide
    rw [hd, hcard, ZMod.card]
    norm_num

/-! ### Rank-2 Hamming weight and rank-1 testing (Lemmas `rk2hw` & `rk1test`, `main.tex:239-316`) -/

/-- A matrix of rank at least `2` over a field has two linearly independent columns. -/
theorem exists_linearIndependent_cols_of_two_le_rank {F : Type*} [Field F] {n m : ℕ}
    {M : Matrix (Fin n) (Fin m) F} (hrk : 2 ≤ M.rank) :
    ∃ j₁ j₂ : Fin m, LinearIndependent F ![M.col j₁, M.col j₂] := by
  have hfr : 2 ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := by
    have hrange : LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) :=
      Matrix.range_mulVecLin M
    rw [Matrix.rank, hrange] at hrk
    exact hrk
  have hnot : ¬ ∃ c : Fin n → F, Submodule.span F (Set.range M.col) ≤ Submodule.span F {c} := by
    rintro ⟨c, hc⟩
    have hc_le : Module.finrank F (Submodule.span F {c}) ≤ 1 := by
      by_cases hc0 : c = 0
      · rw [hc0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hc0]
    have hle : Module.finrank F (Submodule.span F (Set.range M.col)) ≤ 1 :=
      (Submodule.finrank_mono hc).trans hc_le
    omega
  have hne : ∃ j₁ : Fin m, M.col j₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨0, Submodule.span_le.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    simp [h j]
  obtain ⟨j₁, hj₁⟩ := hne
  have hne2 : ∃ j₂ : Fin m, M.col j₂ ∉ Submodule.span F {M.col j₁} := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨M.col j₁, Submodule.span_le.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h j
  obtain ⟨j₂, hj₂⟩ := hne2
  refine ⟨j₁, j₂, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : g 0 • M.col j₁ + g 1 • M.col j₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hj₂
    rw [Submodule.mem_span_singleton]
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have h2 : g 1 • M.col j₂ = -(g 0 • M.col j₁) := eq_neg_of_add_eq_zero_right hcomb
    calc (-(g 1)⁻¹ * g 0) • M.col j₁
        = (g 1)⁻¹ • (-(g 0 • M.col j₁)) := by rw [neg_mul, neg_smul, smul_neg, mul_smul]
      _ = (g 1)⁻¹ • (g 1 • M.col j₂) := by rw [h2]
      _ = M.col j₂ := inv_smul_smul₀ h1 _
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hcomb
    exact hcomb.resolve_right hj₁
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- **Lemma `rk2hw` (`main.tex:239-247`)**, parameter form: for any subspace `U ⊆ F ^ n` with
nonzero-word weight lower bound `d`, any matrix `M ∈ U ⊗ U` of rank at least `2` has Hamming weight
at least `(1 + 1 / |F|) * d ^ 2`. -/
theorem matrixHammingWeight_ge_of_rank_ge_two_of_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {U : Submodule F (Fin n → F)} {d : ℕ}
    (hd : ∀ u ∈ U, u ≠ 0 → d ≤ hammingNorm u)
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ matrixTensorCode U U) (hrk : 2 ≤ M.rank) :
    (1 + 1 / (Fintype.card F : ℝ)) * (d : ℝ) ^ 2 ≤ (matrixHammingWeight M : ℝ) := by
  obtain ⟨j₁, j₂, hli⟩ := exists_linearIndependent_cols_of_two_le_rank hrk
  have hover := mul_card_union_vecSupport_ge hd (hM.2 j₁) (hM.2 j₂) hli
  set S := vecSupport (M.col j₁) ∪ vecSupport (M.col j₂)
  have hrow_ge : S.card * d ≤ matrixHammingWeight M := by
    rw [matrixHammingWeight_eq_sum_rows]
    calc S.card * d = ∑ _i ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, hammingNorm (M i) := Finset.sum_le_sum fun i hi => by
          refine hd (M i) (hM.1 i) ?_
          intro hrow0
          rcases Finset.mem_union.1 hi with h1 | h2
          · exact (Finset.mem_filter.1 h1).2 (congrFun hrow0 j₁)
          · exact (Finset.mem_filter.1 h2).2 (congrFun hrow0 j₂)
      _ ≤ ∑ i : Fin n, hammingNorm (M i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hint : (Fintype.card F + 1) * d * d ≤ Fintype.card F * matrixHammingWeight M := by
    calc (Fintype.card F + 1) * d * d
        ≤ Fintype.card F * S.card * d := Nat.mul_le_mul_right d hover
      _ = Fintype.card F * (S.card * d) := mul_assoc _ _ _
      _ ≤ Fintype.card F * matrixHammingWeight M := Nat.mul_le_mul_left _ hrow_ge
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hreal : ((Fintype.card F : ℝ) + 1) * (d : ℝ) * (d : ℝ) ≤
      (Fintype.card F : ℝ) * (matrixHammingWeight M : ℝ) := by
    exact_mod_cast hint
  have hmul : (1 + 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) = (Fintype.card F : ℝ) + 1 := by
    field_simp
  nlinarith

/-- **Lemma `rk2hw` (`main.tex:239-247`)**: for any subspace `U ⊆ F ^ n` and any matrix
`M ∈ U ⊗ U` of rank at least `2`, `‖M‖₀ ≥ (1 + 1 / |F|) * ‖U‖₀ ^ 2`. -/
theorem matrixHammingWeight_ge_of_rank_ge_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (U : Submodule F (Fin n → F)) {M : Matrix (Fin n) (Fin n) F}
    (hM : M ∈ matrixTensorCode U U) (hrk : 2 ≤ M.rank) :
    (1 + 1 / (Fintype.card F : ℝ)) * (Set.hammingMinDist (U : Set (Fin n → F)) : ℝ) ^ 2 ≤
      (matrixHammingWeight M : ℝ) :=
  matrixHammingWeight_ge_of_rank_ge_two_of_bound
    (fun _ hu hu0 => Set.hammingMinDist_le_hammingNorm U.zero_mem hu hu0) hM hrk

/-- Every rank-1 matrix over a field factors as an outer product `u vᵀ` with `u ≠ 0` and `v ≠ 0`. -/
theorem exists_vecMulVec_of_rank_eq_one {F : Type*} [Field F] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) F} (hrk : X.rank = 1) :
    ∃ (u : Fin n → F) (v : Fin m → F), u ≠ 0 ∧ v ≠ 0 ∧ X = Matrix.vecMulVec u v := by
  have hrange : LinearMap.range X.mulVecLin = Submodule.span F (Set.range X.col) :=
    Matrix.range_mulVecLin X
  have hfr : Module.finrank F (Submodule.span F (Set.range X.col)) = 1 := by
    rw [Matrix.rank, hrange] at hrk
    exact hrk
  have hne : ∃ j₀ : Fin m, X.col j₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : Submodule.span F (Set.range X.col) = ⊥ :=
      Submodule.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    rw [hbot, finrank_bot] at hfr
    exact zero_ne_one hfr
  obtain ⟨j₀, hj₀⟩ := hne
  have hle : Submodule.span F {X.col j₀} ≤ Submodule.span F (Set.range X.col) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨j₀, rfl⟩)
  have heq : Submodule.span F {X.col j₀} = Submodule.span F (Set.range X.col) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hj₀, hfr])
  have hcol : ∀ j : Fin m, ∃ c : F, c • X.col j₀ = X.col j := fun j =>
    Submodule.mem_span_singleton.1 (heq.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose v hv using hcol
  refine ⟨X.col j₀, v, hj₀, ?_, ?_⟩
  · intro hv0
    have := hv j₀
    rw [hv0, Pi.zero_apply, zero_smul] at this
    exact hj₀ this.symm
  · ext i j
    have h := congrFun (hv j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.vecMulVec_apply] at h ⊢
    rw [mul_comm, h]

/-- Every symmetric rank-1 matrix over any field `F` has the form `α • (u uᵀ)` with `α ≠ 0` and
`u ≠ 0` (handling both characteristic `2` and odd characteristic where `α` need not be a square). -/
theorem symmetric_rank_one_eq_smul_vecMulVec {F : Type*} [Field F] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) F} (hsym : Xᵀ = X) (hrk : X.rank = 1) :
    ∃ (α : F) (u : Fin n → F), α ≠ 0 ∧ u ≠ 0 ∧ X = α • Matrix.vecMulVec u u := by
  obtain ⟨u, v, hu0, hv0, hX⟩ := exists_vecMulVec_of_rank_eq_one hrk
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu0
  have hv_eq : ∀ j : Fin n, v j = (v i₀ / u i₀) * u j := fun j => by
    have hsym_ij := congrFun (congrFun hsym j) i₀
    rw [Matrix.transpose_apply, hX, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at hsym_ij
    -- u i₀ * v j = u j * v i₀
    calc v j = (u i₀ * v j) / u i₀ := (mul_div_cancel_left₀ (v j) hi₀).symm
      _ = (u j * v i₀) / u i₀ := by rw [hsym_ij]
      _ = (v i₀ / u i₀) * u j := by ring
  have hα : v i₀ / u i₀ ≠ 0 := by
    intro h0
    apply hv0
    ext j
    rw [hv_eq j, h0, zero_mul, Pi.zero_apply]
  refine ⟨v i₀ / u i₀, u, hα, hu0, ?_⟩
  ext i j
  rw [hX, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hv_eq j]
  ring

/-- Left and right multiplication by a full-column-rank matrix `C` preserves matrix rank:
`rank (C * X * Cᵀ) = rank X`. -/
theorem rank_mul_mul_transpose_eq {F : Type*} [Field F] {N n : ℕ}
    {C : Matrix (Fin N) (Fin n) F} (hC : Function.Injective C.mulVecLin)
    (X : Matrix (Fin n) (Fin n) F) :
    (C * X * Cᵀ).rank = X.rank := by
  have h1 : (C * X).rank = X.rank := by
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective C.mulVecLin hC _).finrank_eq.symm
  have h2 : (C * X * Cᵀ).rank = (C * X).rank := by
    rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [(Submodule.equivMapOfInjective C.mulVecLin hC _).finrank_eq.symm]
    exact Matrix.rank_transpose (C * X)
  exact h2.trans h1

/-- Every matrix `C * X * Cᵀ` lies in `U ⊗ U` where `U = range C.mulVecLin`. -/
theorem mul_mul_transpose_mem_matrixTensorCode {F : Type*} [CommRing F] {N n : ℕ}
    (C : Matrix (Fin N) (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    C * X * Cᵀ ∈ matrixTensorCode (LinearMap.range C.mulVecLin) (LinearMap.range C.mulVecLin) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine ⟨(C * X) i, ?_⟩
    ext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · refine ⟨(X * Cᵀ).col j, ?_⟩
    ext i
    rw [Matrix.mul_assoc]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.col_apply]

/-- **Lemma `rk1test` (`main.tex:298-316`, Rank-1 Testing via Hamming Weight of a Linear
Transformation)**: for a generator matrix `C ∈ F ^ (N × n)` of an `ε`-balanced linear code of
distance parameter `d ≥ 1` and any `X ∈ F ^ (n × n)`:
1. if `X.rank = 1`, then `‖C * X * Cᵀ‖₀ ≤ (1 + ε) ^ 2 * d ^ 2`;
2. if `2 ≤ X.rank`, then `‖C * X * Cᵀ‖₀ ≥ (1 + 1 / |F|) * d ^ 2`. -/
theorem rank_one_testing {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N n : ℕ}
    {C : Matrix (Fin N) (Fin n) F} {ε : ℝ} {d : ℕ}
    (hC : IsEpsBalanced C.mulVecLin ε d) (hd : 1 ≤ d) (X : Matrix (Fin n) (Fin n) F) :
    (X.rank = 1 → (matrixHammingWeight (C * X * Cᵀ) : ℝ) ≤ (1 + ε) ^ 2 * (d : ℝ) ^ 2) ∧
    (2 ≤ X.rank → (1 + 1 / (Fintype.card F : ℝ)) * (d : ℝ) ^ 2 ≤
      (matrixHammingWeight (C * X * Cᵀ) : ℝ)) := by
  have hCinj : Function.Injective C.mulVecLin := hC.injective hd
  constructor
  · intro hrk1
    obtain ⟨u, v, hu0, hv0, rfl⟩ := exists_vecMulVec_of_rank_eq_one hrk1
    have hprod : C * Matrix.vecMulVec u v * Cᵀ =
        Matrix.vecMulVec (C.mulVecLin u) (C.mulVecLin v) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      congr 1
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hprod, matrixHammingWeight_vecMulVec, Nat.cast_mul]
    have hu := (hC.bounds hu0).2
    have hv := (hC.bounds hv0).2
    have hu0' : (0 : ℝ) ≤ (hammingNorm (C.mulVecLin u) : ℝ) := Nat.cast_nonneg _
    have hv0' : (0 : ℝ) ≤ (hammingNorm (C.mulVecLin v) : ℝ) := Nat.cast_nonneg _
    calc (hammingNorm (C.mulVecLin u) : ℝ) * (hammingNorm (C.mulVecLin v) : ℝ)
        ≤ ((1 + ε) * (d : ℝ)) * ((1 + ε) * (d : ℝ)) := mul_le_mul hu hv hv0' (hu0'.trans hu)
      _ = (1 + ε) ^ 2 * (d : ℝ) ^ 2 := by ring
  · intro hrk2
    have hrk' : 2 ≤ (C * X * Cᵀ).rank := by
      rwa [rank_mul_mul_transpose_eq hCinj X]
    have hmem := mul_mul_transpose_mem_matrixTensorCode C X
    refine matrixHammingWeight_ge_of_rank_ge_two_of_bound (U := LinearMap.range C.mulVecLin)
      (d := d) ?_ hmem hrk'
    rintro _ ⟨x, rfl⟩ hx0
    have hx : x ≠ 0 := fun h => hx0 (by simp [h])
    exact_mod_cast (hC.bounds hx).1

end Papers.arxiv_2503_11131
