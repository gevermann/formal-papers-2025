module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Wood, "Exploring Commutative Matrix
   Multiplication Schemes via Flip Graphs", arXiv:2506.22113, https://arxiv.org/abs/2506.22113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Core Definitions: Matrix Multiplication Tensors, Schemes, and Flip Graphs

This module defines the algebraic and graph-theoretic objects of Isaac Wood's
*Exploring Commutative Matrix Multiplication Schemes via Flip Graphs* (`arXiv:2506.22113`):

* General 3-tensors in `U₁ ⊗[F] U₂ ⊗[F] U₃`, rank-one tensors, tensor rank `tensorRank`, and
  multiset schemes `TensorScheme` (Definitions 2.3 and 2.5, `main.tex:124-134`).
* The matrix multiplication tensor `matMulTensor` ($\mathcal{M}_{l,m,n}$) and standard scheme
  `standardScheme` ($T_{l,m,n}$) (Definitions 2.1 and 2.5, `main.tex:95-101, 132-134`).
* Non-commutative flip (`IsFlip`), repaired reduction (`IsReduction`), plus (`IsPlus`), the
  undirected flip graph `flipGraph`, and the directed adaptive flip relation `AdaptiveFlipStep`
  (Definitions 2.7, 2.8, 2.9, 2.13, and 2.14, `main.tex:142-206`).
* The commutative quotient tensor space `CommTensorSpace` ($(U_1 \otimes U_1 \otimes U_2) / S$),
  the commutative matrix multiplication tensor `commMatMulTensor` ($\mathcal{M}'_{l,m,n}$),
  commutative tensor rank `commTensorRank`, commutative schemes `CommTensorScheme`, and the
  commutative adaptive flip graph (Definitions 3.2 and 3.3, `main.tex:308-321`).

## Formalization notes

* Schemes are formalized as finite multisets of rank-one tensors (matching the formal-sum
  semantics of Kauers–Moosbauer 2023 and Arai et al. 2024 without set-collision artifacts).
* In Definition 2.8 (`main.tex:154-161`), the proportionality hypothesis is written with
  `aₜ = α i • a i` so that the updated factors `c i + (α i * β i) • cₜ` preserve the tensor sum
  over every field `F` (see `NonCommFlip.lean` for counterexamples to the literal wording).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2506_22113

/-! ### General 3-tensors, rank-one tensors, tensor rank, and schemes -/

section GeneralTensor

variable (F : Type*) [Field F]
variable {U₁ U₂ U₃ : Type*} [AddCommGroup U₁] [Module F U₁]
variable [AddCommGroup U₂] [Module F U₂] [AddCommGroup U₃] [Module F U₃]

/-- A pure (rank-one) 3-tensor `(u₁ ⊗ₜ[F] u₂) ⊗ₜ[F] u₃` in `U₁ ⊗[F] U₂ ⊗[F] U₃`. -/
abbrev pureTensor (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) : U₁ ⊗[F] U₂ ⊗[F] U₃ :=
  (u₁ ⊗ₜ[F] u₂) ⊗ₜ[F] u₃

@[simp]
theorem pureTensor_zero_left (u₂ : U₂) (u₃ : U₃) :
    pureTensor F (0 : U₁) u₂ u₃ = 0 := by
  simp [pureTensor]

@[simp]
theorem pureTensor_zero_mid (u₁ : U₁) (u₃ : U₃) :
    pureTensor F u₁ (0 : U₂) u₃ = 0 := by
  simp [pureTensor]

theorem pureTensor_zero_right (u₁ : U₁) (u₂ : U₂) :
    pureTensor F u₁ u₂ (0 : U₃) = 0 := by
  simp [pureTensor]

theorem pureTensor_add_left (a₁ a₂ : U₁) (b : U₂) (c : U₃) :
    pureTensor F (a₁ + a₂) b c = pureTensor F a₁ b c + pureTensor F a₂ b c := by
  simp [pureTensor, TensorProduct.add_tmul]

theorem pureTensor_add_mid (a : U₁) (b₁ b₂ : U₂) (c : U₃) :
    pureTensor F a (b₁ + b₂) c = pureTensor F a b₁ c + pureTensor F a b₂ c := by
  simp [pureTensor, TensorProduct.tmul_add, TensorProduct.add_tmul]

theorem pureTensor_add_right (a : U₁) (b : U₂) (c₁ c₂ : U₃) :
    pureTensor F a b (c₁ + c₂) = pureTensor F a b c₁ + pureTensor F a b c₂ := by
  simp [pureTensor, TensorProduct.tmul_add]

theorem pureTensor_sub_left (a₁ a₂ : U₁) (b : U₂) (c : U₃) :
    pureTensor F (a₁ - a₂) b c = pureTensor F a₁ b c - pureTensor F a₂ b c := by
  simp [pureTensor, TensorProduct.sub_tmul]

theorem pureTensor_sub_mid (a : U₁) (b₁ b₂ : U₂) (c : U₃) :
    pureTensor F a (b₁ - b₂) c = pureTensor F a b₁ c - pureTensor F a b₂ c := by
  simp [pureTensor, TensorProduct.tmul_sub, TensorProduct.sub_tmul]

theorem pureTensor_sub_right (a : U₁) (b : U₂) (c₁ c₂ : U₃) :
    pureTensor F a b (c₁ - c₂) = pureTensor F a b c₁ - pureTensor F a b c₂ := by
  simp [pureTensor, TensorProduct.tmul_sub]

theorem pureTensor_neg_left (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F (-a) b c = -pureTensor F a b c := by
  simp [pureTensor, TensorProduct.neg_tmul]

theorem pureTensor_neg_mid (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F a (-b) c = -pureTensor F a b c := by
  simp [pureTensor, TensorProduct.tmul_neg, TensorProduct.neg_tmul]

theorem pureTensor_neg_right (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F a b (-c) = -pureTensor F a b c := by
  simp [pureTensor, TensorProduct.tmul_neg]

theorem pureTensor_smul_left (r : F) (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F (r • a) b c = r • pureTensor F a b c := by
  simp [pureTensor, TensorProduct.smul_tmul']

theorem pureTensor_smul_mid (r : F) (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F a (r • b) c = r • pureTensor F a b c := by
  simp [pureTensor, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem pureTensor_smul_right (r : F) (a : U₁) (b : U₂) (c : U₃) :
    pureTensor F a b (r • c) = r • pureTensor F a b c := by
  simp [pureTensor, TensorProduct.tmul_smul]

theorem pureTensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → U₁) (b : U₂) (c : U₃) :
    pureTensor F (∑ i ∈ s, f i) b c = ∑ i ∈ s, pureTensor F (f i) b c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, pureTensor_add_left, ih, Finset.sum_insert hi]

theorem pureTensor_sum_mid {ι : Type*} (s : Finset ι) (a : U₁) (f : ι → U₂) (c : U₃) :
    pureTensor F a (∑ i ∈ s, f i) c = ∑ i ∈ s, pureTensor F a (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, pureTensor_add_mid, ih, Finset.sum_insert hi]

theorem pureTensor_sum_right {ι : Type*} (s : Finset ι) (a : U₁) (b : U₂) (f : ι → U₃) :
    pureTensor F a b (∑ i ∈ s, f i) = ∑ i ∈ s, pureTensor F a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, pureTensor_add_right, ih, Finset.sum_insert hi]

/-- Universal linear lift from `U₁ ⊗[F] U₂ ⊗[F] U₃` out of a trilinear map
`f : U₁ →ₗ[F] U₂ →ₗ[F] U₃ →ₗ[F] W`. -/
noncomputable def liftTensor3 {W : Type*} [AddCommGroup W] [Module F W]
    (f : U₁ →ₗ[F] U₂ →ₗ[F] U₃ →ₗ[F] W) : (U₁ ⊗[F] U₂ ⊗[F] U₃) →ₗ[F] W :=
  TensorProduct.lift (TensorProduct.lift f)

/-- Evaluation of `liftTensor3` on a pure tensor. -/
@[simp]
theorem liftTensor3_pureTensor {W : Type*} [AddCommGroup W] [Module F W]
    (f : U₁ →ₗ[F] U₂ →ₗ[F] U₃ →ₗ[F] W) (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) :
    liftTensor3 F f (pureTensor F u₁ u₂ u₃) = f u₁ u₂ u₃ := by
  simp [liftTensor3, pureTensor]

/-- A 3-tensor `t : U₁ ⊗[F] U₂ ⊗[F] U₃` is *rank one* if `t = u₁ ⊗ₜ u₂ ⊗ₜ u₃` for some
`u₁, u₂, u₃` (Definition 2.3, `main.tex:124-126`). -/
def IsRankOne (t : U₁ ⊗[F] U₂ ⊗[F] U₃) : Prop :=
  ∃ u₁ u₂ u₃, t = pureTensor F u₁ u₂ u₃

/-- Characterization of `IsRankOne`. -/
theorem isRankOne_iff {t : U₁ ⊗[F] U₂ ⊗[F] U₃} :
    IsRankOne F t ↔ ∃ u₁ u₂ u₃, t = pureTensor F u₁ u₂ u₃ :=
  Iff.rfl

/-- Every pure tensor is rank one. -/
@[simp]
theorem isRankOne_pureTensor (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) :
    IsRankOne F (pureTensor F u₁ u₂ u₃) :=
  ⟨u₁, u₂, u₃, rfl⟩

/-- The zero tensor is rank one (`0 ⊗ₜ 0 ⊗ₜ 0`). -/
@[simp]
theorem isRankOne_zero : IsRankOne F (0 : U₁ ⊗[F] U₂ ⊗[F] U₃) :=
  ⟨0, 0, 0, by simp⟩

/-- Scalar multiples of rank-one tensors are rank one. -/
theorem IsRankOne.smul {t : U₁ ⊗[F] U₂ ⊗[F] U₃} (ht : IsRankOne F t) (r : F) :
    IsRankOne F (r • t) := by
  rcases ht with ⟨u₁, u₂, u₃, rfl⟩
  exact ⟨r • u₁, u₂, u₃, (pureTensor_smul_left F r u₁ u₂ u₃).symm⟩

/-- Negations of rank-one tensors are rank one. -/
theorem IsRankOne.neg {t : U₁ ⊗[F] U₂ ⊗[F] U₃} (ht : IsRankOne F t) :
    IsRankOne F (-t) := by
  rcases ht with ⟨u₁, u₂, u₃, rfl⟩
  exact ⟨-u₁, u₂, u₃, (pureTensor_neg_left F u₁ u₂ u₃).symm⟩

/-- Every element of `U₁ ⊗[F] U₂ ⊗[F] U₃` is a finite sum of rank-one tensors. -/
theorem exists_rankOne_sum (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    ∃ (r : ℕ) (t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃),
      (∀ p, IsRankOne F (t p)) ∧ ∑ p, t p = T := by
  have h12 : ∀ z : U₁ ⊗[F] U₂, ∃ (r : ℕ) (u : Fin r → U₁) (v : Fin r → U₂),
      ∑ p, u p ⊗ₜ[F] v p = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul u v => exact ⟨1, fun _ ↦ u, fun _ ↦ v, by simp⟩
    | add x y ihx ihy =>
      rcases ihx with ⟨r₁, u₁, v₁, hx⟩
      rcases ihy with ⟨r₂, u₂, v₂, hy⟩
      refine ⟨r₁ + r₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hx, hy]
  induction T using TensorProduct.inductionOn with
  | tmul z w =>
    rcases h12 z with ⟨r, u, v, rfl⟩
    refine ⟨r, fun p ↦ pureTensor F (u p) (v p) w, fun p ↦ isRankOne_pureTensor F _ _ _, ?_⟩
    rw [TensorProduct.sum_tmul]
  | add x y ihx ihy =>
    rcases ihx with ⟨r₁, t₁, hr₁, hx⟩
    rcases ihy with ⟨r₂, t₂, hr₂, hy⟩
    refine ⟨r₁ + r₂, Fin.append t₁ t₂, fun p ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
      · simpa [Fin.append_left] using hr₁ i
      · simpa [Fin.append_right] using hr₂ j
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, hx, hy]

/-- The *tensor rank* $\mathrm{rk}(T)$ of `T : U₁ ⊗[F] U₂ ⊗[F] U₃`: the minimum `r : ℕ` such that
`T` is a sum of `r` rank-one tensors (Definition 2.3, `main.tex:124-126`). -/
noncomputable def tensorRank (T : U₁ ⊗[F] U₂ ⊗[F] U₃) : ℕ :=
  sInf { r : ℕ | ∃ t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃, (∀ p, IsRankOne F (t p)) ∧ ∑ p, t p = T }

/-- Every tensor admits a rank-one decomposition of size `tensorRank F T`. -/
theorem exists_rankOne_sum_eq_tensorRank (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    ∃ t : Fin (tensorRank F T) → U₁ ⊗[F] U₂ ⊗[F] U₃,
      (∀ p, IsRankOne F (t p)) ∧ ∑ p, t p = T :=
  let ⟨r, hr⟩ := exists_rankOne_sum F T
  Nat.sInf_mem (s := { r : ℕ | ∃ t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃,
    (∀ p, IsRankOne F (t p)) ∧ ∑ p, t p = T }) ⟨r, hr⟩

/-- Upper bound characterization for `tensorRank`. -/
theorem tensorRank_le_iff {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {r : ℕ} :
    tensorRank F T ≤ r ↔
      ∃ t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃, (∀ p, IsRankOne F (t p)) ∧ ∑ p, t p = T := by
  constructor
  · intro hle
    rcases exists_rankOne_sum_eq_tensorRank F T with ⟨t, ht, hsum⟩
    let k := tensorRank F T
    have hk : k + (r - k) = r := Nat.add_sub_of_le hle
    let g : Fin (k + (r - k)) → U₁ ⊗[F] U₂ ⊗[F] U₃ :=
      Fin.addCases t (fun _ : Fin (r - k) ↦ (0 : U₁ ⊗[F] U₂ ⊗[F] U₃))
    refine ⟨fun p ↦ g (p.cast hk.symm), fun p ↦ ?_, ?_⟩
    · dsimp only
      generalize p.cast hk.symm = q
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
      · simpa [g] using ht i
      · simp [g]
    · have heq : ∑ p : Fin r, g (p.cast hk.symm) = ∑ q : Fin (k + (r - k)), g q :=
        (finCongr hk).sum_comp (fun p ↦ g (p.cast hk.symm)) |>.symm.trans <|
          Finset.sum_congr rfl fun q _ ↦ by simp [finCongr]
      rw [heq, Fin.sum_univ_add]
      simp only [g, Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero]
      exact hsum
  · intro h
    exact Nat.sInf_le h

/-- The zero tensor has rank `0`. -/
@[simp]
theorem tensorRank_zero : tensorRank F (0 : U₁ ⊗[F] U₂ ⊗[F] U₃) = 0 :=
  Nat.eq_zero_of_le_zero <| (tensorRank_le_iff F).2 ⟨Fin.elim0, fun p ↦ Fin.elim0 p, by simp⟩

/-- A tensor has rank `0` if and only if it is `0`. -/
@[simp]
theorem tensorRank_eq_zero_iff {T : U₁ ⊗[F] U₂ ⊗[F] U₃} :
    tensorRank F T = 0 ↔ T = 0 := by
  constructor
  · intro h
    rcases exists_rankOne_sum_eq_tensorRank F T with ⟨t, _, hsum⟩
    rw [← hsum]
    have hempty : IsEmpty (Fin (tensorRank F T)) := by rw [h]; infer_instance
    exact Finset.sum_eq_zero fun p _ ↦ hempty.elim p
  · rintro rfl
    exact tensorRank_zero F

/-- Every pure tensor has rank at most `1`. -/
theorem tensorRank_pureTensor_le (u₁ : U₁) (u₂ : U₂) (u₃ : U₃) :
    tensorRank F (pureTensor F u₁ u₂ u₃) ≤ 1 :=
  (tensorRank_le_iff F).2 ⟨fun _ ↦ pureTensor F u₁ u₂ u₃, fun _ ↦ isRankOne_pureTensor F _ _ _,
    by simp⟩

/-- A finite multiset decomposition of a 3-tensor `T : U₁ ⊗[F] U₂ ⊗[F] U₃` into rank-one
tensors (generalizing Definition 2.5, `main.tex:132-134`). -/
@[ext]
structure TensorScheme (T : U₁ ⊗[F] U₂ ⊗[F] U₃) where
  /-- The multiset of rank-one tensor summands. -/
  terms : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)
  /-- Every summand is a rank-one tensor. -/
  isRankOne : ∀ t ∈ terms, IsRankOne F t
  /-- The summands add up to `T`. -/
  sum_eq : terms.sum = T

/-- The rank (number of summands) of a `TensorScheme`. -/
def TensorScheme.rank {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T) : ℕ :=
  S.terms.card

/-- The rank of a `TensorScheme` equals the cardinality of its underlying multiset of terms. -/
theorem TensorScheme.rank_eq_card {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T) :
    S.rank = S.terms.card := by
  rfl

/-- Constructing a `TensorScheme` from an indexed family `Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃`. -/
def TensorScheme.ofFin {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {r : ℕ}
    (t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃) (ht : ∀ p, IsRankOne F (t p))
    (hsum : ∑ p, t p = T) : TensorScheme F T where
  terms := Finset.univ.val.map t
  isRankOne := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
    exact ht p
  sum_eq := by simpa [Finset.sum] using hsum

/-- The rank of `TensorScheme.ofFin` equals the index size `r`. -/
@[simp]
theorem TensorScheme.rank_ofFin {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {r : ℕ}
    (t : Fin r → U₁ ⊗[F] U₂ ⊗[F] U₃) (ht : ∀ p, IsRankOne F (t p))
    (hsum : ∑ p, t p = T) :
    (TensorScheme.ofFin F t ht hsum).rank = r := by
  simp [TensorScheme.rank, TensorScheme.ofFin]

private lemma fin_sum_list_get {M : Type*} [AddCommMonoid M] (l : List M) :
    (∑ p : Fin l.length, l[p]) = l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (∑ p : Fin (xs.length + 1), (x :: xs)[p]) = x + xs.sum
    rw [Fin.sum_univ_succ, ← ih]
    rfl

/-- The tensor rank of `T` is bounded above by the rank of any scheme for `T`. -/
theorem TensorScheme.tensorRank_le_rank {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T) :
    tensorRank F T ≤ S.rank := by
  obtain ⟨l, hl⟩ : ∃ l : List (U₁ ⊗[F] U₂ ⊗[F] U₃), (l : Multiset _) = S.terms :=
    Quotient.exists_rep S.terms
  have hcard : S.rank = l.length := by rw [TensorScheme.rank, ← hl]; simp
  rw [hcard]
  refine (tensorRank_le_iff F).2 ⟨fun p ↦ l[p], fun p ↦ ?_, ?_⟩
  · exact S.isRankOne _ (hl ▸ Multiset.mem_coe.2 (List.getElem_mem p.2))
  · rw [fin_sum_list_get, ← Multiset.sum_coe, hl, S.sum_eq]

/-- Every tensor `T` admits a scheme whose rank equals `tensorRank F T`. -/
theorem exists_tensorScheme_rank_eq (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    ∃ S : TensorScheme F T, S.rank = tensorRank F T := by
  rcases exists_rankOne_sum_eq_tensorRank F T with ⟨t, ht, hsum⟩
  exact ⟨TensorScheme.ofFin F t ht hsum, TensorScheme.rank_ofFin F t ht hsum⟩

/-- Every `TensorScheme F T` is nonempty (via an optimal scheme). -/
instance instNonemptyTensorScheme (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    Nonempty (TensorScheme F T) :=
  let ⟨S, _⟩ := exists_tensorScheme_rank_eq F T
  ⟨S⟩

/-! ### Matrix multiplication tensor and standard scheme (Definitions 2.1 and 2.5) -/

/-- The standard matrix basis unit `E_{i,j}` over `F`. -/
abbrev matUnit {p q : ℕ} (i : Fin p) (j : Fin q) : Matrix (Fin p) (Fin q) F :=
  Matrix.single i j (1 : F)

/-- Entrywise evaluation of `matUnit F i j`. -/
theorem matUnit_apply {p q : ℕ} (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin q) :
    matUnit F i j a b = if i = a ∧ j = b then 1 else 0 := by
  simp [matUnit, Matrix.single]

/-- Ambient 3-tensor space $V_{1,l,m} \otimes V_{2,m,n} \otimes V_{3,n,l}$ for `(l, m, n)`
matrix multiplication (Definition 2.1, `main.tex:95-101`). -/
abbrev MatMulTensorSpace (l m n : ℕ) :=
  Matrix (Fin l) (Fin m) F ⊗[F] Matrix (Fin m) (Fin n) F ⊗[F] Matrix (Fin n) (Fin l) F

/-- The `(l, m, n)` matrix multiplication tensor
$\mathcal{M}_{l,m,n} = \sum_{i,j,k} a_{ij} \otimes b_{jk} \otimes c_{ki}$
(Definition 2.1, `main.tex:95-101`). -/
noncomputable def matMulTensor (l m n : ℕ) : MatMulTensorSpace F l m n :=
  ∑ i : Fin l, ∑ j : Fin m, ∑ k : Fin n,
    pureTensor F (matUnit F i j) (matUnit F j k) (matUnit F k i)

/-- Explicit triple-sum expansion of `matMulTensor`. -/
theorem matMulTensor_eq_sum (l m n : ℕ) :
    matMulTensor F l m n =
      ∑ i : Fin l, ∑ j : Fin m, ∑ k : Fin n,
        pureTensor F (matUnit F i j) (matUnit F j k) (matUnit F k i) := by
  rfl

/-- An `(l, m, n)` scheme for matrix multiplication (Definition 2.5, `main.tex:132-134`). -/
abbrev MatMulScheme (l m n : ℕ) :=
  TensorScheme F (matMulTensor F l m n)

/-- The standard `(l, m, n)` scheme $T_{l,m,n}$ of rank `l * m * n`
(Definition 2.5, `main.tex:132-134`). -/
noncomputable def standardScheme (l m n : ℕ) : MatMulScheme F l m n where
  terms := (Finset.univ : Finset (Fin l × Fin m × Fin n)).val.map
    fun p ↦ pureTensor F (matUnit F p.1 p.2.1) (matUnit F p.2.1 p.2.2) (matUnit F p.2.2 p.1)
  isRankOne := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
    exact isRankOne_pureTensor F _ _ _
  sum_eq := by
    change ∑ p : Fin l × Fin m × Fin n,
      pureTensor F (matUnit F p.1 p.2.1) (matUnit F p.2.1 p.2.2) (matUnit F p.2.2 p.1) =
      matMulTensor F l m n
    rw [matMulTensor, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]

/-- The standard `(l, m, n)` scheme has rank `l * m * n`. -/
@[simp]
theorem standardScheme_rank (l m n : ℕ) :
    (standardScheme F l m n).rank = l * m * n := by
  simp [TensorScheme.rank, standardScheme, mul_assoc]

/-! ### Non-commutative flip, reduction, plus, and flip graphs -/

/-- Pairwise flip relation on rank-one tensors allowing any permutation of the three tensor
factors (Definition 2.7, `main.tex:142-152`). -/
def IsFlipPair (t₁ t₂ x₁ x₂ : U₁ ⊗[F] U₂ ⊗[F] U₃) : Prop :=
  (∃ a b₁ b₂ c₁ c₂,
      t₁ = pureTensor F a b₁ c₁ ∧ t₂ = pureTensor F a b₂ c₂ ∧
      x₁ = pureTensor F a (b₁ + b₂) c₁ ∧ x₂ = pureTensor F a b₂ (c₂ - c₁)) ∨
  (∃ a b₁ b₂ c₁ c₂,
      t₁ = pureTensor F a b₁ c₁ ∧ t₂ = pureTensor F a b₂ c₂ ∧
      x₁ = pureTensor F a b₁ (c₁ + c₂) ∧ x₂ = pureTensor F a (b₂ - b₁) c₂) ∨
  (∃ a₁ a₂ b c₁ c₂,
      t₁ = pureTensor F a₁ b c₁ ∧ t₂ = pureTensor F a₂ b c₂ ∧
      x₁ = pureTensor F (a₁ + a₂) b c₁ ∧ x₂ = pureTensor F a₂ b (c₂ - c₁)) ∨
  (∃ a₁ a₂ b c₁ c₂,
      t₁ = pureTensor F a₁ b c₁ ∧ t₂ = pureTensor F a₂ b c₂ ∧
      x₁ = pureTensor F a₁ b (c₁ + c₂) ∧ x₂ = pureTensor F (a₂ - a₁) b c₂) ∨
  (∃ a₁ a₂ b₁ b₂ c,
      t₁ = pureTensor F a₁ b₁ c ∧ t₂ = pureTensor F a₂ b₂ c ∧
      x₁ = pureTensor F (a₁ + a₂) b₁ c ∧ x₂ = pureTensor F a₂ (b₂ - b₁) c) ∨
  (∃ a₁ a₂ b₁ b₂ c,
      t₁ = pureTensor F a₁ b₁ c ∧ t₂ = pureTensor F a₂ b₂ c ∧
      x₁ = pureTensor F a₁ (b₁ + b₂) c ∧ x₂ = pureTensor F (a₂ - a₁) b₂ c)

private theorem IsFlipPair.cases6 {P : U₁ ⊗[F] U₂ ⊗[F] U₃ → U₁ ⊗[F] U₂ ⊗[F] U₃ →
    U₁ ⊗[F] U₂ ⊗[F] U₃ → U₁ ⊗[F] U₂ ⊗[F] U₃ → Prop}
    {t₁ t₂ x₁ x₂ : U₁ ⊗[F] U₂ ⊗[F] U₃} (h : IsFlipPair F t₁ t₂ x₁ x₂)
    (h1 : ∀ a b₁ b₂ c₁ c₂, P (pureTensor F a b₁ c₁) (pureTensor F a b₂ c₂)
      (pureTensor F a (b₁ + b₂) c₁) (pureTensor F a b₂ (c₂ - c₁)))
    (h2 : ∀ a b₁ b₂ c₁ c₂, P (pureTensor F a b₁ c₁) (pureTensor F a b₂ c₂)
      (pureTensor F a b₁ (c₁ + c₂)) (pureTensor F a (b₂ - b₁) c₂))
    (h3 : ∀ a₁ a₂ b c₁ c₂, P (pureTensor F a₁ b c₁) (pureTensor F a₂ b c₂)
      (pureTensor F (a₁ + a₂) b c₁) (pureTensor F a₂ b (c₂ - c₁)))
    (h4 : ∀ a₁ a₂ b c₁ c₂, P (pureTensor F a₁ b c₁) (pureTensor F a₂ b c₂)
      (pureTensor F a₁ b (c₁ + c₂)) (pureTensor F (a₂ - a₁) b c₂))
    (h5 : ∀ a₁ a₂ b₁ b₂ c, P (pureTensor F a₁ b₁ c) (pureTensor F a₂ b₂ c)
      (pureTensor F (a₁ + a₂) b₁ c) (pureTensor F a₂ (b₂ - b₁) c))
    (h6 : ∀ a₁ a₂ b₁ b₂ c, P (pureTensor F a₁ b₁ c) (pureTensor F a₂ b₂ c)
      (pureTensor F a₁ (b₁ + b₂) c) (pureTensor F (a₂ - a₁) b₂ c)) :
    P t₁ t₂ x₁ x₂ := by
  rcases h with
    ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩
  · exact h1 a b₁ b₂ c₁ c₂
  · exact h2 a b₁ b₂ c₁ c₂
  · exact h3 a₁ a₂ b c₁ c₂
  · exact h4 a₁ a₂ b c₁ c₂
  · exact h5 a₁ a₂ b₁ b₂ c
  · exact h6 a₁ a₂ b₁ b₂ c

/-- Every flip pair preserves the sum of its two summands. -/
theorem IsFlipPair.sum_eq {t₁ t₂ x₁ x₂ : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (h : IsFlipPair F t₁ t₂ x₁ x₂) : x₁ + x₂ = t₁ + t₂ :=
  h.cases6 F (P := fun t₁ t₂ x₁ x₂ ↦ x₁ + x₂ = t₁ + t₂)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_mid, pureTensor_sub_right]; abel)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_right, pureTensor_sub_mid]; abel)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_left, pureTensor_sub_right]; abel)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_right, pureTensor_sub_left]; abel)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_left, pureTensor_sub_mid]; abel)
    (fun _ _ _ _ _ ↦ by rw [pureTensor_add_mid, pureTensor_sub_left]; abel)

/-- The flip pair relation is symmetric over every field `F`. -/
theorem IsFlipPair.symm {t₁ t₂ x₁ x₂ : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (h : IsFlipPair F t₁ t₂ x₁ x₂) : IsFlipPair F x₁ x₂ t₁ t₂ :=
  h.cases6 F (P := fun t₁ t₂ x₁ x₂ ↦ IsFlipPair F x₁ x₂ t₁ t₂)
    (fun a b₁ b₂ c₁ c₂ ↦ Or.inl ⟨a, b₁ + b₂, -b₂, c₁, c₁ - c₂, rfl,
      by rw [pureTensor_neg_mid, ← pureTensor_neg_right, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_mid, pureTensor_neg_right, neg_neg]⟩)
    (fun a b₁ b₂ c₁ c₂ ↦ Or.inr <| Or.inl ⟨a, b₁, b₁ - b₂, c₁ + c₂, -c₂, rfl,
      by rw [pureTensor_neg_right, ← pureTensor_neg_mid, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_mid, pureTensor_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b c₁ c₂ ↦ Or.inr <| Or.inr <| Or.inl ⟨a₁ + a₂, -a₂, b, c₁, c₁ - c₂, rfl,
      by rw [pureTensor_neg_left, ← pureTensor_neg_right, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_left, pureTensor_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b c₁ c₂ ↦ Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a₁, a₁ - a₂, b, c₁ + c₂, -c₂, rfl,
      by rw [pureTensor_neg_right, ← pureTensor_neg_left, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_left, pureTensor_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b₁ b₂ c ↦ Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨a₁ + a₂, -a₂, b₁, b₁ - b₂, c, rfl,
      by rw [pureTensor_neg_left, ← pureTensor_neg_mid, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_left, pureTensor_neg_mid, neg_neg]⟩)
    (fun a₁ a₂ b₁ b₂ c ↦ Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨a₁, a₁ - a₂, b₁ + b₂, -b₂, c, rfl,
      by rw [pureTensor_neg_mid, ← pureTensor_neg_left, neg_sub], by simp,
      by rw [sub_sub_cancel_left, pureTensor_neg_left, pureTensor_neg_mid, neg_neg]⟩)

/-- `S'` is a *flip* of `S` (Definition 2.7, `main.tex:142-152`). -/
def IsFlip {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S S' : TensorScheme F T) : Prop :=
  ∃ t₁ t₂ x₁ x₂ R,
    IsFlipPair F t₁ t₂ x₁ x₂ ∧
    S.terms = t₁ ::ₘ t₂ ::ₘ R ∧
    S'.terms = x₁ ::ₘ x₂ ::ₘ R

/-- `IsFlip` is symmetric. -/
theorem IsFlip.symm {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    (h : IsFlip F S S') : IsFlip F S' S := by
  rcases h with ⟨t₁, t₂, x₁, x₂, R, hpair, hS, hS'⟩
  exact ⟨x₁, x₂, t₁, t₂, R, hpair.symm, hS', hS⟩

/-- Every flip preserves the scheme rank. -/
theorem IsFlip.rank_eq {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    (h : IsFlip F S S') : S'.rank = S.rank := by
  rcases h with ⟨t₁, t₂, x₁, x₂, R, _, hS, hS'⟩
  simp [TensorScheme.rank, hS, hS']

/-- `S'` is a *reduction* of `S` (repaired Definition 2.8, `main.tex:154-161`):
the proportionality condition is `aₜ = α i • a i` so that replacing the selected block by
`a i ⊗ b i ⊗ (c i + (α i * β i) • cₜ)` preserves the tensor sum over every field `F`. -/
def IsReduction {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S S' : TensorScheme F T) : Prop :=
  ∃ (k : ℕ) (a : Fin k → U₁) (b : Fin k → U₂) (c : Fin k → U₃)
    (aₜ : U₁) (bₜ : U₂) (cₜ : U₃) (α β : Fin k → F)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)),
    (∀ i, aₜ = α i • a i) ∧
    bₜ = ∑ i, β i • b i ∧
    S.terms =
      pureTensor F aₜ bₜ cₜ ::ₘ
        (Finset.univ.val.map fun i ↦ pureTensor F (a i) (b i) (c i)) + R ∧
    S'.terms =
      (Finset.univ.val.map fun i ↦
        pureTensor F (a i) (b i) (c i + (α i * β i) • cₜ)) + R

/-- Algebraic sum preservation for the repaired reduction rule. -/
theorem reduction_sum_eq {k : ℕ} (a : Fin k → U₁) (b : Fin k → U₂) (c : Fin k → U₃)
    (aₜ : U₁) (bₜ : U₂) (cₜ : U₃) (α β : Fin k → F)
    (ha : ∀ i, aₜ = α i • a i) (hb : bₜ = ∑ i, β i • b i) :
    ∑ i, pureTensor F (a i) (b i) (c i + (α i * β i) • cₜ) =
      pureTensor F aₜ bₜ cₜ + ∑ i, pureTensor F (a i) (b i) (c i) := by
  rw [hb, pureTensor_sum_mid]
  simp only [pureTensor_add_right, Finset.sum_add_distrib, pureTensor_smul_right]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ha i, pureTensor_smul_mid, pureTensor_smul_left, mul_comm, mul_smul]

/-- Every reduction decreases the scheme rank by `1`. -/
theorem IsReduction.rank_eq {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    (h : IsReduction F S S') : S'.rank + 1 = S.rank := by
  rcases h with ⟨k, a, b, c, aₜ, bₜ, cₜ, α, β, R, _, _, hS, hS'⟩
  simp [TensorScheme.rank, hS, hS', add_assoc, add_comm, add_left_comm]

/-- A scheme `S` is *reducible* if it admits a reduction (Definition 2.8, `main.tex:154-161`). -/
def IsReducible {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T) : Prop :=
  ∃ S', IsReduction F S S'

/-- Dropping a zero summand is a (trivial) reduction (Remark 2.11, `main.tex:173-175`). -/
theorem isReduction_of_zero_cons {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    (h : S.terms = 0 ::ₘ S'.terms) : IsReduction F S S' := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 0, 0, 0, Fin.elim0, Fin.elim0, S'.terms,
    fun i ↦ Fin.elim0 i, by simp, ?_, ?_⟩
  · simpa using h
  · simp

/-- The undirected *flip graph* on schemes for `T` (Definition 2.9, `main.tex:163-165`). -/
def flipGraph (T : U₁ ⊗[F] U₂ ⊗[F] U₃) : SimpleGraph (TensorScheme F T) where
  Adj S₁ S₂ := S₁ ≠ S₂ ∧ (IsFlip F S₁ S₂ ∨ IsReduction F S₁ S₂ ∨ IsReduction F S₂ S₁)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hf | hr | hr
    · exact Or.inl hf.symm
    · exact Or.inr (Or.inr hr)
    · exact Or.inr (Or.inl hr)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The `(l, m, n)` flip graph (Definition 2.9, `main.tex:163-165`). -/
noncomputable abbrev matMulFlipGraph (l m n : ℕ) : SimpleGraph (MatMulScheme F l m n) :=
  flipGraph F (matMulTensor F l m n)

/-- Pair-to-triple replacement for the *plus* operation (Definition 2.13, `main.tex:181-200`). -/
def IsPlusTriple (t₁ t₂ x₁ x₂ x₃ : U₁ ⊗[F] U₂ ⊗[F] U₃) : Prop :=
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = pureTensor F a₁ b₁ c₁ ∧ t₂ = pureTensor F a₂ b₂ c₂ ∧
      x₁ = pureTensor F a₁ (b₁ + b₂) c₁ ∧ x₂ = pureTensor F (a₂ - a₁) b₂ c₂ ∧
      x₃ = pureTensor F a₁ b₂ (c₂ - c₁)) ∨
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = pureTensor F a₁ b₁ c₁ ∧ t₂ = pureTensor F a₂ b₂ c₂ ∧
      x₁ = pureTensor F a₁ b₁ (c₁ + c₂) ∧ x₂ = pureTensor F a₂ (b₂ - b₁) c₂ ∧
      x₃ = pureTensor F (a₂ - a₁) b₁ c₂) ∨
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = pureTensor F a₁ b₁ c₁ ∧ t₂ = pureTensor F a₂ b₂ c₂ ∧
      x₁ = pureTensor F (a₁ + a₂) b₁ c₁ ∧ x₂ = pureTensor F a₂ b₂ (c₂ - c₁) ∧
      x₃ = pureTensor F a₂ (b₂ - b₁) c₁)

/-- Every plus triple preserves the tensor sum. -/
theorem IsPlusTriple.sum_eq {t₁ t₂ x₁ x₂ x₃ : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (h : IsPlusTriple F t₁ t₂ x₁ x₂ x₃) : x₁ + x₂ + x₃ = t₁ + t₂ := by
  rcases h with
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩
  · rw [pureTensor_add_mid, pureTensor_sub_left, pureTensor_sub_right]; abel
  · rw [pureTensor_add_right, pureTensor_sub_mid, pureTensor_sub_left]; abel
  · rw [pureTensor_add_left, pureTensor_sub_right, pureTensor_sub_mid]; abel

/-- `S'` is a *plus* of `S` (Definition 2.13, `main.tex:181-200`). -/
def IsPlus {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S S' : TensorScheme F T) : Prop :=
  ∃ t₁ t₂ x₁ x₂ x₃ R,
    IsPlusTriple F t₁ t₂ x₁ x₂ x₃ ∧
    S.terms = t₁ ::ₘ t₂ ::ₘ R ∧
    S'.terms = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R

/-- Every plus operation increases the scheme rank by `1`. -/
theorem IsPlus.rank_eq {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    (h : IsPlus F S S') : S'.rank = S.rank + 1 := by
  rcases h with ⟨t₁, t₂, x₁, x₂, x₃, R, _, hS, hS'⟩
  simp [TensorScheme.rank, hS, hS']

/-- Directed edge relation of the *adaptive flip graph* (Definition 2.14, `main.tex:204-206`). -/
def AdaptiveFlipStep {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S₁ S₂ : TensorScheme F T) : Prop :=
  IsFlip F S₁ S₂ ∨ IsPlus F S₁ S₂ ∨ IsReduction F S₁ S₂

/-- Underlying undirected graph of the adaptive flip graph (for weak connectivity). -/
def adaptiveFlipGraph (T : U₁ ⊗[F] U₂ ⊗[F] U₃) : SimpleGraph (TensorScheme F T) where
  Adj S₁ S₂ := S₁ ≠ S₂ ∧ (AdaptiveFlipStep F S₁ S₂ ∨ AdaptiveFlipStep F S₂ S₁)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Underlying undirected graph of the adaptive `(l, m, n)` flip graph. -/
noncomputable abbrev adaptiveMatMulFlipGraph (l m n : ℕ) : SimpleGraph (MatMulScheme F l m n) :=
  adaptiveFlipGraph F (matMulTensor F l m n)

/-- Construct a flip edge from a flip pair matching two terms of `S`. -/
theorem isFlip_of_pair {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    {t₁ t₂ x₁ x₂ : U₁ ⊗[F] U₂ ⊗[F] U₃} {R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)}
    (hpair : IsFlipPair F t₁ t₂ x₁ x₂) (hS : S.terms = t₁ ::ₘ t₂ ::ₘ R)
    (hS' : S'.terms = x₁ ::ₘ x₂ ::ₘ R) : IsFlip F S S' :=
  ⟨t₁, t₂, x₁, x₂, R, hpair, hS, hS'⟩

/-- Adjacency in `flipGraph` from a flip step. -/
theorem flipGraph_reachable_of_flip {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsFlip F S₁ S₂) : (flipGraph F T).Reachable S₁ S₂ := by
  by_cases heq : S₁ = S₂
  · subst heq; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨heq, Or.inl h⟩

/-- Adjacency in `flipGraph` from a reduction step. -/
theorem flipGraph_reachable_of_reduction {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsReduction F S₁ S₂) : (flipGraph F T).Reachable S₁ S₂ := by
  by_cases heq : S₁ = S₂
  · subst heq; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨heq, Or.inr (Or.inl h)⟩

/-- Adjacency in `flipGraph` from a reverse reduction step. -/
theorem flipGraph_reachable_of_reduction_symm {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsReduction F S₂ S₁) : (flipGraph F T).Reachable S₁ S₂ :=
  (flipGraph_reachable_of_reduction F h).symm

/-- Construct a plus edge from a plus triple matching two terms of `S`. -/
theorem isPlus_of_triple {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S S' : TensorScheme F T}
    {t₁ t₂ x₁ x₂ x₃ : U₁ ⊗[F] U₂ ⊗[F] U₃} {R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)}
    (htriple : IsPlusTriple F t₁ t₂ x₁ x₂ x₃) (hS : S.terms = t₁ ::ₘ t₂ ::ₘ R)
    (hS' : S'.terms = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R) : IsPlus F S S' :=
  ⟨t₁, t₂, x₁, x₂, x₃, R, htriple, hS, hS'⟩

/-- `AdaptiveFlipStep` holds for any flip. -/
theorem adaptiveFlipStep_of_flip {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsFlip F S₁ S₂) : AdaptiveFlipStep F S₁ S₂ :=
  Or.inl h

/-- `AdaptiveFlipStep` holds for any plus operation. -/
theorem adaptiveFlipStep_of_plus {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsPlus F S₁ S₂) : AdaptiveFlipStep F S₁ S₂ :=
  Or.inr (Or.inl h)

/-- `AdaptiveFlipStep` holds for any reduction. -/
theorem adaptiveFlipStep_of_reduction {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsReduction F S₁ S₂) : AdaptiveFlipStep F S₁ S₂ :=
  Or.inr (Or.inr h)

/-- Any adaptive flip step requires `2 ≤ S₁.rank` unless it is a reduction of rank `1`. -/
theorem AdaptiveFlipStep.cases {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : AdaptiveFlipStep F S₁ S₂) :
    IsFlip F S₁ S₂ ∨ IsPlus F S₁ S₂ ∨ IsReduction F S₁ S₂ :=
  h

/-- Reachability in `adaptiveFlipGraph` from a directed adaptive flip step. -/
theorem adaptiveFlipGraph_reachable_of_step {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : AdaptiveFlipStep F S₁ S₂) : (adaptiveFlipGraph F T).Reachable S₁ S₂ := by
  by_cases heq : S₁ = S₂
  · subst heq; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨heq, Or.inl h⟩

/-- Any scheme with `IsFlipPair` witnesses `2 ≤ S.rank`. -/
theorem IsFlip.two_le_rank {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsFlip F S₁ S₂) : 2 ≤ S₁.rank := by
  rcases h with ⟨t₁, t₂, _, _, R, _, hS, _⟩
  rw [TensorScheme.rank_eq_card, hS]
  simp

/-- Any scheme admitting a plus step has `2 ≤ S.rank`. -/
theorem IsPlus.two_le_rank {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : IsPlus F S₁ S₂) : 2 ≤ S₁.rank := by
  rcases h with ⟨t₁, t₂, _, _, _, R, _, hS, _⟩
  rw [TensorScheme.rank_eq_card, hS]
  simp

/-- Flip pair with shared first factor, adding in the second and subtracting in the third. -/
theorem isFlipPair_first_addMid (a : U₁) (b₁ b₂ : U₂) (c₁ c₂ : U₃) :
    IsFlipPair F (pureTensor F a b₁ c₁) (pureTensor F a b₂ c₂)
      (pureTensor F a (b₁ + b₂) c₁) (pureTensor F a b₂ (c₂ - c₁)) :=
  Or.inl ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩

/-- Flip pair with shared first factor, adding in the third and subtracting in the second. -/
theorem isFlipPair_first_addRight (a : U₁) (b₁ b₂ : U₂) (c₁ c₂ : U₃) :
    IsFlipPair F (pureTensor F a b₁ c₁) (pureTensor F a b₂ c₂)
      (pureTensor F a b₁ (c₁ + c₂)) (pureTensor F a (b₂ - b₁) c₂) :=
  Or.inr (Or.inl ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩)

/-- Flip pair with shared second factor, adding in the first and subtracting in the third. -/
theorem isFlipPair_mid_addLeft (a₁ a₂ : U₁) (b : U₂) (c₁ c₂ : U₃) :
    IsFlipPair F (pureTensor F a₁ b c₁) (pureTensor F a₂ b c₂)
      (pureTensor F (a₁ + a₂) b c₁) (pureTensor F a₂ b (c₂ - c₁)) :=
  Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩))

/-- Flip pair with shared second factor, adding in the third and subtracting in the first. -/
theorem isFlipPair_mid_addRight (a₁ a₂ : U₁) (b : U₂) (c₁ c₂ : U₃) :
    IsFlipPair F (pureTensor F a₁ b c₁) (pureTensor F a₂ b c₂)
      (pureTensor F a₁ b (c₁ + c₂)) (pureTensor F (a₂ - a₁) b c₂) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩)))

/-- Flip pair with shared third factor, adding in the first and subtracting in the second. -/
theorem isFlipPair_right_addLeft (a₁ a₂ : U₁) (b₁ b₂ : U₂) (c : U₃) :
    IsFlipPair F (pureTensor F a₁ b₁ c) (pureTensor F a₂ b₂ c)
      (pureTensor F (a₁ + a₂) b₁ c) (pureTensor F a₂ (b₂ - b₁) c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩))))

/-- Flip pair with shared third factor, adding in the second and subtracting in the first. -/
theorem isFlipPair_right_addMid (a₁ a₂ : U₁) (b₁ b₂ : U₂) (c : U₃) :
    IsFlipPair F (pureTensor F a₁ b₁ c) (pureTensor F a₂ b₂ c)
      (pureTensor F a₁ (b₁ + b₂) c) (pureTensor F (a₂ - a₁) b₂ c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩))))

/-- First variant of `IsPlusTriple` (Definition 2.13, `main.tex:184-186`). -/
theorem isPlusTriple_variant1 (a₁ a₂ : U₁) (b₁ b₂ : U₂) (c₁ c₂ : U₃) :
    IsPlusTriple F (pureTensor F a₁ b₁ c₁) (pureTensor F a₂ b₂ c₂)
      (pureTensor F a₁ (b₁ + b₂) c₁) (pureTensor F (a₂ - a₁) b₂ c₂)
      (pureTensor F a₁ b₂ (c₂ - c₁)) :=
  Or.inl ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩

/-- Second variant of `IsPlusTriple` (Definition 2.13, `main.tex:190-192`). -/
theorem isPlusTriple_variant2 (a₁ a₂ : U₁) (b₁ b₂ : U₂) (c₁ c₂ : U₃) :
    IsPlusTriple F (pureTensor F a₁ b₁ c₁) (pureTensor F a₂ b₂ c₂)
      (pureTensor F a₁ b₁ (c₁ + c₂)) (pureTensor F a₂ (b₂ - b₁) c₂)
      (pureTensor F (a₂ - a₁) b₁ c₂) :=
  Or.inr (Or.inl ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩)

/-- Third variant of `IsPlusTriple` (Definition 2.13, `main.tex:196-198`). -/
theorem isPlusTriple_variant3 (a₁ a₂ : U₁) (b₁ b₂ : U₂) (c₁ c₂ : U₃) :
    IsPlusTriple F (pureTensor F a₁ b₁ c₁) (pureTensor F a₂ b₂ c₂)
      (pureTensor F (a₁ + a₂) b₁ c₁) (pureTensor F a₂ b₂ (c₂ - c₁))
      (pureTensor F a₂ (b₂ - b₁) c₁) :=
  Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩)

end GeneralTensor

/-! ### Commutative quotient tensor space and commutative flip graph (Definitions 3.2 and 3.3) -/

section CommutativeTensor

variable (F : Type*) [Field F]

/-- The symmetry submodule $S = \mathrm{span}\{u_{11} \otimes u_{12} \otimes u_2 -
u_{12} \otimes u_{11} \otimes u_2\}$ inside $U_1 \otimes U_1 \otimes U_2$
(Definition 3.2, `main.tex:308-314`). -/
def symSwapSubmodule (U₁ U₂ : Type*) [AddCommGroup U₁] [Module F U₁]
    [AddCommGroup U₂] [Module F U₂] : Submodule F (U₁ ⊗[F] U₁ ⊗[F] U₂) :=
  Submodule.span F
    { t | ∃ (u₁ u₂ : U₁) (w : U₂), t = pureTensor F u₁ u₂ w - pureTensor F u₂ u₁ w }

/-- The commutative quotient tensor space $U = (U_1 \otimes U_1 \otimes U_2) / S$
(Definition 3.2, `main.tex:308-314`). -/
abbrev CommTensorSpace (U₁ U₂ : Type*) [AddCommGroup U₁] [Module F U₁]
    [AddCommGroup U₂] [Module F U₂] :=
  (U₁ ⊗[F] U₁ ⊗[F] U₂) ⧸ symSwapSubmodule F U₁ U₂

variable {U₁ U₂ : Type*} [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]

/-- A rank-one commutative tensor $\alpha \otimes \beta \otimes \gamma + S \in U$
(Definition 3.2, `main.tex:313`). -/
noncomputable def commPure (u₁ u₂ : U₁) (w : U₂) : CommTensorSpace F U₁ U₂ :=
  Submodule.Quotient.mk (pureTensor F u₁ u₂ w)

/-- Swapping the first two slots of a rank-one commutative tensor leaves it unchanged. -/
theorem commPure_swap (u₁ u₂ : U₁) (w : U₂) :
    commPure F u₁ u₂ w = commPure F u₂ u₁ w := by
  rw [commPure, commPure, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨u₁, u₂, w, rfl⟩

@[simp]
theorem commPure_zero_left (u₂ : U₁) (w : U₂) : commPure F (0 : U₁) u₂ w = 0 := by
  simp [commPure]

@[simp]
theorem commPure_zero_mid (u₁ : U₁) (w : U₂) : commPure F u₁ (0 : U₁) w = 0 := by
  simp [commPure]

@[simp]
theorem commPure_zero_right (u₁ u₂ : U₁) : commPure F u₁ u₂ (0 : U₂) = 0 := by
  simp [commPure]

theorem commPure_add_left (a₁ a₂ b : U₁) (c : U₂) :
    commPure F (a₁ + a₂) b c = commPure F a₁ b c + commPure F a₂ b c := by
  simp [commPure, pureTensor_add_left]

theorem commPure_add_mid (a b₁ b₂ : U₁) (c : U₂) :
    commPure F a (b₁ + b₂) c = commPure F a b₁ c + commPure F a b₂ c := by
  simp [commPure, pureTensor_add_mid]

theorem commPure_add_right (a b : U₁) (c₁ c₂ : U₂) :
    commPure F a b (c₁ + c₂) = commPure F a b c₁ + commPure F a b c₂ := by
  simp [commPure, pureTensor_add_right]

theorem commPure_sub_left (a₁ a₂ b : U₁) (c : U₂) :
    commPure F (a₁ - a₂) b c = commPure F a₁ b c - commPure F a₂ b c := by
  simp [commPure, pureTensor_sub_left]

theorem commPure_sub_mid (a b₁ b₂ : U₁) (c : U₂) :
    commPure F a (b₁ - b₂) c = commPure F a b₁ c - commPure F a b₂ c := by
  simp [commPure, pureTensor_sub_mid]

theorem commPure_sub_right (a b : U₁) (c₁ c₂ : U₂) :
    commPure F a b (c₁ - c₂) = commPure F a b c₁ - commPure F a b c₂ := by
  simp [commPure, pureTensor_sub_right]

theorem commPure_neg_left (a b : U₁) (c : U₂) :
    commPure F (-a) b c = -commPure F a b c := by
  simp [commPure, pureTensor_neg_left]

theorem commPure_neg_mid (a b : U₁) (c : U₂) :
    commPure F a (-b) c = -commPure F a b c := by
  simp [commPure, pureTensor_neg_mid]

theorem commPure_neg_right (a b : U₁) (c : U₂) :
    commPure F a b (-c) = -commPure F a b c := by
  simp [commPure, pureTensor_neg_right]

theorem commPure_smul_left (r : F) (a b : U₁) (c : U₂) :
    commPure F (r • a) b c = r • commPure F a b c := by
  simp [commPure, pureTensor_smul_left]

theorem commPure_smul_mid (r : F) (a b : U₁) (c : U₂) :
    commPure F a (r • b) c = r • commPure F a b c := by
  simp [commPure, pureTensor_smul_mid]

theorem commPure_smul_right (r : F) (a b : U₁) (c : U₂) :
    commPure F a b (r • c) = r • commPure F a b c := by
  simp [commPure]

theorem commPure_sum_left {ι : Type*} (s : Finset ι) (f : ι → U₁) (b : U₁) (c : U₂) :
    commPure F (∑ i ∈ s, f i) b c = ∑ i ∈ s, commPure F (f i) b c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, commPure_add_left, ih, Finset.sum_insert hi]

theorem commPure_sum_mid {ι : Type*} (s : Finset ι) (a : U₁) (f : ι → U₁) (c : U₂) :
    commPure F a (∑ i ∈ s, f i) c = ∑ i ∈ s, commPure F a (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, commPure_add_mid, ih, Finset.sum_insert hi]

theorem commPure_sum_right {ι : Type*} (s : Finset ι) (a b : U₁) (f : ι → U₂) :
    commPure F a b (∑ i ∈ s, f i) = ∑ i ∈ s, commPure F a b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, commPure_add_right, ih, Finset.sum_insert hi]

/-- Universal linear lift from the commutative quotient tensor space `CommTensorSpace F U₁ U₂`
out of a trilinear map `f : U₁ →ₗ[F] U₁ →ₗ[F] U₂ →ₗ[F] W` symmetric in its first two arguments. -/
noncomputable def liftCommTensor {W : Type*} [AddCommGroup W] [Module F W]
    (f : U₁ →ₗ[F] U₁ →ₗ[F] U₂ →ₗ[F] W)
    (hsymm : ∀ u₁ u₂ w, f u₁ u₂ w = f u₂ u₁ w) :
    CommTensorSpace F U₁ U₂ →ₗ[F] W :=
  (symSwapSubmodule F U₁ U₂).liftQ (liftTensor3 F f) <| by
    rw [symSwapSubmodule, Submodule.span_le]
    rintro t ⟨u₁, u₂, w, rfl⟩
    simp [LinearMap.mem_ker, hsymm u₁ u₂ w]

/-- Evaluation of `liftCommTensor` on a pure commutative tensor. -/
@[simp]
theorem liftCommTensor_commPure {W : Type*} [AddCommGroup W] [Module F W]
    (f : U₁ →ₗ[F] U₁ →ₗ[F] U₂ →ₗ[F] W)
    (hsymm : ∀ u₁ u₂ w, f u₁ u₂ w = f u₂ u₁ w)
    (u₁ u₂ : U₁) (w : U₂) :
    liftCommTensor F f hsymm (commPure F u₁ u₂ w) = f u₁ u₂ w := by
  simp [liftCommTensor, commPure]

/-- A commutative tensor `t : CommTensorSpace F U₁ U₂` is *rank one* if it equals
`commPure F α β γ` for some `α, β : U₁` and `γ : U₂` (Definition 3.2, `main.tex:313`). -/
def IsCommRankOne (t : CommTensorSpace F U₁ U₂) : Prop :=
  ∃ α β γ, t = commPure F α β γ

/-- Characterization of `IsCommRankOne`. -/
theorem isCommRankOne_iff {t : CommTensorSpace F U₁ U₂} :
    IsCommRankOne F t ↔ ∃ α β γ, t = commPure F α β γ :=
  Iff.rfl

/-- Every `commPure` tensor is rank one. -/
@[simp]
theorem isCommRankOne_commPure (α β : U₁) (γ : U₂) :
    IsCommRankOne F (commPure F α β γ) :=
  ⟨α, β, γ, rfl⟩

/-- The zero commutative tensor is rank one. -/
@[simp]
theorem isCommRankOne_zero : IsCommRankOne F (0 : CommTensorSpace F U₁ U₂) :=
  ⟨0, 0, 0, by simp⟩

/-- Every element of `CommTensorSpace F U₁ U₂` is a finite sum of rank-one commutative tensors. -/
theorem exists_commRankOne_sum (T : CommTensorSpace F U₁ U₂) :
    ∃ (r : ℕ) (t : Fin r → CommTensorSpace F U₁ U₂),
      (∀ p, IsCommRankOne F (t p)) ∧ ∑ p, t p = T := by
  rcases Submodule.Quotient.mk_surjective (symSwapSubmodule F U₁ U₂) T with ⟨T₀, rfl⟩
  rcases exists_rankOne_sum F T₀ with ⟨r, t, ht, hsum⟩
  refine ⟨r, fun p ↦ (symSwapSubmodule F U₁ U₂).mkQ (t p), fun p ↦ ?_, ?_⟩
  · rcases ht p with ⟨a, b, c, htp⟩
    exact ⟨a, b, c, by dsimp only; rw [htp]; rfl⟩
  · rw [← map_sum, hsum]; rfl

/-- The *commutative tensor rank* $\mathrm{rk}'(T)$ of `T : CommTensorSpace F U₁ U₂`
(Definition 3.2, `main.tex:313`). -/
noncomputable def commTensorRank (T : CommTensorSpace F U₁ U₂) : ℕ :=
  sInf { r : ℕ | ∃ t : Fin r → CommTensorSpace F U₁ U₂,
    (∀ p, IsCommRankOne F (t p)) ∧ ∑ p, t p = T }

/-- Every commutative tensor admits a decomposition of size `commTensorRank F T`. -/
theorem exists_commRankOne_sum_eq_rank (T : CommTensorSpace F U₁ U₂) :
    ∃ t : Fin (commTensorRank F T) → CommTensorSpace F U₁ U₂,
      (∀ p, IsCommRankOne F (t p)) ∧ ∑ p, t p = T :=
  let ⟨r, hr⟩ := exists_commRankOne_sum F T
  Nat.sInf_mem (s := { r : ℕ | ∃ t : Fin r → CommTensorSpace F U₁ U₂,
    (∀ p, IsCommRankOne F (t p)) ∧ ∑ p, t p = T }) ⟨r, hr⟩

/-- Upper bound characterization for `commTensorRank`. -/
theorem commTensorRank_le_iff {T : CommTensorSpace F U₁ U₂} {r : ℕ} :
    commTensorRank F T ≤ r ↔
      ∃ t : Fin r → CommTensorSpace F U₁ U₂,
        (∀ p, IsCommRankOne F (t p)) ∧ ∑ p, t p = T := by
  constructor
  · intro hle
    rcases exists_commRankOne_sum_eq_rank F T with ⟨t, ht, hsum⟩
    let k := commTensorRank F T
    have hk : k + (r - k) = r := Nat.add_sub_of_le hle
    let g : Fin (k + (r - k)) → CommTensorSpace F U₁ U₂ :=
      Fin.addCases t (fun _ : Fin (r - k) ↦ (0 : CommTensorSpace F U₁ U₂))
    refine ⟨fun p ↦ g (p.cast hk.symm), fun p ↦ ?_, ?_⟩
    · dsimp only
      generalize p.cast hk.symm = q
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q
      · simpa [g] using ht i
      · simp [g]
    · have heq : ∑ p : Fin r, g (p.cast hk.symm) = ∑ q : Fin (k + (r - k)), g q :=
        (finCongr hk).sum_comp (fun p ↦ g (p.cast hk.symm)) |>.symm.trans <|
          Finset.sum_congr rfl fun q _ ↦ by simp [finCongr]
      rw [heq, Fin.sum_univ_add]
      simp only [g, Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero]
      exact hsum
  · intro h
    exact Nat.sInf_le h

/-- A finite multiset decomposition of a commutative tensor `T` into rank-one commutative
tensors (Definition 3.2, `main.tex:313`). -/
@[ext]
structure CommTensorScheme (T : CommTensorSpace F U₁ U₂) where
  /-- The multiset of rank-one commutative tensor summands. -/
  terms : Multiset (CommTensorSpace F U₁ U₂)
  /-- Every summand is a rank-one commutative tensor. -/
  isRankOne : ∀ t ∈ terms, IsCommRankOne F t
  /-- The summands add up to `T`. -/
  sum_eq : terms.sum = T

/-- The rank (number of summands) of a `CommTensorScheme`. -/
def CommTensorScheme.rank {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T) : ℕ :=
  S.terms.card

/-- The rank of a `CommTensorScheme` equals the cardinality of its underlying multiset of terms. -/
theorem CommTensorScheme.rank_eq_card {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T) :
    S.rank = S.terms.card := by
  rfl

/-- Constructing a `CommTensorScheme` from an indexed family. -/
def CommTensorScheme.ofFin {T : CommTensorSpace F U₁ U₂} {r : ℕ}
    (t : Fin r → CommTensorSpace F U₁ U₂) (ht : ∀ p, IsCommRankOne F (t p))
    (hsum : ∑ p, t p = T) : CommTensorScheme F T where
  terms := Finset.univ.val.map t
  isRankOne := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
    exact ht p
  sum_eq := by simpa [Finset.sum] using hsum

/-- The rank of `CommTensorScheme.ofFin` equals `r`. -/
@[simp]
theorem CommTensorScheme.rank_ofFin {T : CommTensorSpace F U₁ U₂} {r : ℕ}
    (t : Fin r → CommTensorSpace F U₁ U₂) (ht : ∀ p, IsCommRankOne F (t p))
    (hsum : ∑ p, t p = T) :
    (CommTensorScheme.ofFin F t ht hsum).rank = r := by
  simp [CommTensorScheme.rank, CommTensorScheme.ofFin]

/-- `commTensorRank F T` is bounded above by the rank of any `CommTensorScheme F T`. -/
theorem CommTensorScheme.commTensorRank_le_rank {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) : commTensorRank F T ≤ S.rank := by
  obtain ⟨l, hl⟩ : ∃ l : List (CommTensorSpace F U₁ U₂), (l : Multiset _) = S.terms :=
    Quotient.exists_rep S.terms
  have hcard : S.rank = l.length := by rw [CommTensorScheme.rank, ← hl]; simp
  rw [hcard]
  refine (commTensorRank_le_iff F).2 ⟨fun p ↦ l[p], fun p ↦ ?_, ?_⟩
  · exact S.isRankOne _ (hl ▸ Multiset.mem_coe.2 (List.getElem_mem p.2))
  · rw [fin_sum_list_get, ← Multiset.sum_coe, hl, S.sum_eq]

/-- Every commutative tensor admits a scheme realizing `commTensorRank F T`. -/
theorem exists_commTensorScheme_rank_eq (T : CommTensorSpace F U₁ U₂) :
    ∃ S : CommTensorScheme F T, S.rank = commTensorRank F T := by
  rcases exists_commRankOne_sum_eq_rank F T with ⟨t, ht, hsum⟩
  exact ⟨CommTensorScheme.ofFin F t ht hsum, CommTensorScheme.rank_ofFin F t ht hsum⟩

/-- Every `CommTensorScheme F T` is nonempty. -/
instance instNonemptyCommTensorScheme (T : CommTensorSpace F U₁ U₂) :
    Nonempty (CommTensorScheme F T) :=
  let ⟨S, _⟩ := exists_commTensorScheme_rank_eq F T
  ⟨S⟩

/-- Combined input space $U_1 = \mathbb{F}^{l \times m} \times \mathbb{F}^{m \times n}$
for `(l, m, n)` commutative matrix multiplication (Definition 3.2, `main.tex:309`). -/
abbrev CommInputSpace (l m n : ℕ) :=
  Matrix (Fin l) (Fin m) F × Matrix (Fin m) (Fin n) F

/-- Output space $U_2 = \mathbb{F}^{n \times l}$ (Definition 3.2, `main.tex:309`). -/
abbrev CommOutputSpace (n l : ℕ) :=
  Matrix (Fin n) (Fin l) F

/-- Ambient quotient space $U = (U_1 \otimes U_1 \otimes U_2) / S$ for `(l, m, n)` commutative
matrix multiplication (Definition 3.2, `main.tex:309`). -/
abbrev CommMatMulTensorSpace (l m n : ℕ) :=
  CommTensorSpace F (CommInputSpace F l m n) (CommOutputSpace F n l)

/-- Basis element $a_{ij} \in U_1$ (Definition 3.2, `main.tex:309`). -/
abbrev commMatUnitA (l m n : ℕ) (i : Fin l) (j : Fin m) : CommInputSpace F l m n :=
  (matUnit F i j, 0)

/-- Basis element $b_{jk} \in U_1$ (Definition 3.2, `main.tex:309`). -/
abbrev commMatUnitB (l m n : ℕ) (j : Fin m) (k : Fin n) : CommInputSpace F l m n :=
  (0, matUnit F j k)

/-- First projection of `commMatUnitA`. -/
theorem commMatUnitA_fst (l m n : ℕ) (i : Fin l) (j : Fin m) :
    (commMatUnitA F l m n i j).1 = matUnit F i j := by rfl

/-- Second projection of `commMatUnitA`. -/
theorem commMatUnitA_snd (l m n : ℕ) (i : Fin l) (j : Fin m) :
    (commMatUnitA F l m n i j).2 = 0 := by rfl

/-- First projection of `commMatUnitB`. -/
theorem commMatUnitB_fst (l m n : ℕ) (j : Fin m) (k : Fin n) :
    (commMatUnitB F l m n j k).1 = 0 := by rfl

/-- Second projection of `commMatUnitB`. -/
theorem commMatUnitB_snd (l m n : ℕ) (j : Fin m) (k : Fin n) :
    (commMatUnitB F l m n j k).2 = matUnit F j k := by rfl

/-- The `(l, m, n)` matrix multiplication commutative tensor
$\mathcal{M}'_{l,m,n} = \sum_{i,j,k} a_{ij} \otimes b_{jk} \otimes c_{ki} + S \in U$
(Definition 3.2, `main.tex:311-312`). -/
noncomputable def commMatMulTensor (l m n : ℕ) : CommMatMulTensorSpace F l m n :=
  ∑ i : Fin l, ∑ j : Fin m, ∑ k : Fin n,
    commPure F (commMatUnitA F l m n i j) (commMatUnitB F l m n j k) (matUnit F k i)

/-- Explicit triple-sum expansion of `commMatMulTensor`. -/
theorem commMatMulTensor_eq_sum (l m n : ℕ) :
    commMatMulTensor F l m n =
      ∑ i : Fin l, ∑ j : Fin m, ∑ k : Fin n,
        commPure F (commMatUnitA F l m n i j) (commMatUnitB F l m n j k) (matUnit F k i) := by
  rfl

/-- An `(l, m, n)` commutative scheme (Definition 3.2, `main.tex:313`). -/
abbrev CommMatMulScheme (l m n : ℕ) :=
  CommTensorScheme F (commMatMulTensor F l m n)

/-- The standard `(l, m, n)` commutative scheme of rank `l * m * n`. -/
noncomputable def standardCommScheme (l m n : ℕ) : CommMatMulScheme F l m n where
  terms := (Finset.univ : Finset (Fin l × Fin m × Fin n)).val.map fun p ↦
    commPure F (commMatUnitA F l m n p.1 p.2.1) (commMatUnitB F l m n p.2.1 p.2.2)
      (matUnit F p.2.2 p.1)
  isRankOne := by
    intro x hx
    rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
    exact isCommRankOne_commPure F _ _ _
  sum_eq := by
    change ∑ p : Fin l × Fin m × Fin n,
      commPure F (commMatUnitA F l m n p.1 p.2.1) (commMatUnitB F l m n p.2.1 p.2.2)
        (matUnit F p.2.2 p.1) = commMatMulTensor F l m n
    rw [commMatMulTensor, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]

/-- The standard `(l, m, n)` commutative scheme has rank `l * m * n`. -/
@[simp]
theorem standardCommScheme_rank (l m n : ℕ) :
    (standardCommScheme F l m n).rank = l * m * n := by
  simp [CommTensorScheme.rank, standardCommScheme, mul_assoc]

/-- Pairwise flip relation on commutative rank-one tensors in the quotient space `U`
(Definition 3.3, `main.tex:318-321`). -/
def IsCommFlipPair (t₁ t₂ x₁ x₂ : CommTensorSpace F U₁ U₂) : Prop :=
  (∃ a b₁ b₂ c₁ c₂,
      t₁ = commPure F a b₁ c₁ ∧ t₂ = commPure F a b₂ c₂ ∧
      x₁ = commPure F a (b₁ + b₂) c₁ ∧ x₂ = commPure F a b₂ (c₂ - c₁)) ∨
  (∃ a b₁ b₂ c₁ c₂,
      t₁ = commPure F a b₁ c₁ ∧ t₂ = commPure F a b₂ c₂ ∧
      x₁ = commPure F a b₁ (c₁ + c₂) ∧ x₂ = commPure F a (b₂ - b₁) c₂) ∨
  (∃ a₁ a₂ b c₁ c₂,
      t₁ = commPure F a₁ b c₁ ∧ t₂ = commPure F a₂ b c₂ ∧
      x₁ = commPure F (a₁ + a₂) b c₁ ∧ x₂ = commPure F a₂ b (c₂ - c₁)) ∨
  (∃ a₁ a₂ b c₁ c₂,
      t₁ = commPure F a₁ b c₁ ∧ t₂ = commPure F a₂ b c₂ ∧
      x₁ = commPure F a₁ b (c₁ + c₂) ∧ x₂ = commPure F (a₂ - a₁) b c₂) ∨
  (∃ a₁ a₂ b₁ b₂ c,
      t₁ = commPure F a₁ b₁ c ∧ t₂ = commPure F a₂ b₂ c ∧
      x₁ = commPure F (a₁ + a₂) b₁ c ∧ x₂ = commPure F a₂ (b₂ - b₁) c) ∨
  (∃ a₁ a₂ b₁ b₂ c,
      t₁ = commPure F a₁ b₁ c ∧ t₂ = commPure F a₂ b₂ c ∧
      x₁ = commPure F a₁ (b₁ + b₂) c ∧ x₂ = commPure F (a₂ - a₁) b₂ c)

private theorem IsCommFlipPair.cases6 {P : CommTensorSpace F U₁ U₂ → CommTensorSpace F U₁ U₂ →
    CommTensorSpace F U₁ U₂ → CommTensorSpace F U₁ U₂ → Prop}
    {t₁ t₂ x₁ x₂ : CommTensorSpace F U₁ U₂} (h : IsCommFlipPair F t₁ t₂ x₁ x₂)
    (h1 : ∀ a b₁ b₂ c₁ c₂, P (commPure F a b₁ c₁) (commPure F a b₂ c₂)
      (commPure F a (b₁ + b₂) c₁) (commPure F a b₂ (c₂ - c₁)))
    (h2 : ∀ a b₁ b₂ c₁ c₂, P (commPure F a b₁ c₁) (commPure F a b₂ c₂)
      (commPure F a b₁ (c₁ + c₂)) (commPure F a (b₂ - b₁) c₂))
    (h3 : ∀ a₁ a₂ b c₁ c₂, P (commPure F a₁ b c₁) (commPure F a₂ b c₂)
      (commPure F (a₁ + a₂) b c₁) (commPure F a₂ b (c₂ - c₁)))
    (h4 : ∀ a₁ a₂ b c₁ c₂, P (commPure F a₁ b c₁) (commPure F a₂ b c₂)
      (commPure F a₁ b (c₁ + c₂)) (commPure F (a₂ - a₁) b c₂))
    (h5 : ∀ a₁ a₂ b₁ b₂ c, P (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F (a₁ + a₂) b₁ c) (commPure F a₂ (b₂ - b₁) c))
    (h6 : ∀ a₁ a₂ b₁ b₂ c, P (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F a₁ (b₁ + b₂) c) (commPure F (a₂ - a₁) b₂ c)) :
    P t₁ t₂ x₁ x₂ := by
  rcases h with
    ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩
  · exact h1 a b₁ b₂ c₁ c₂
  · exact h2 a b₁ b₂ c₁ c₂
  · exact h3 a₁ a₂ b c₁ c₂
  · exact h4 a₁ a₂ b c₁ c₂
  · exact h5 a₁ a₂ b₁ b₂ c
  · exact h6 a₁ a₂ b₁ b₂ c

/-- Every commutative flip pair preserves the sum of its two summands. -/
theorem IsCommFlipPair.sum_eq {t₁ t₂ x₁ x₂ : CommTensorSpace F U₁ U₂}
    (h : IsCommFlipPair F t₁ t₂ x₁ x₂) : x₁ + x₂ = t₁ + t₂ :=
  h.cases6 F (P := fun t₁ t₂ x₁ x₂ ↦ x₁ + x₂ = t₁ + t₂)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_mid, commPure_sub_right]; abel)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_right, commPure_sub_mid]; abel)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_left, commPure_sub_right]; abel)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_right, commPure_sub_left]; abel)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_left, commPure_sub_mid]; abel)
    (fun _ _ _ _ _ ↦ by rw [commPure_add_mid, commPure_sub_left]; abel)

/-- The commutative flip pair relation is symmetric over every field `F`. -/
theorem IsCommFlipPair.symm {t₁ t₂ x₁ x₂ : CommTensorSpace F U₁ U₂}
    (h : IsCommFlipPair F t₁ t₂ x₁ x₂) : IsCommFlipPair F x₁ x₂ t₁ t₂ :=
  h.cases6 F (P := fun t₁ t₂ x₁ x₂ ↦ IsCommFlipPair F x₁ x₂ t₁ t₂)
    (fun a b₁ b₂ c₁ c₂ ↦ Or.inl ⟨a, b₁ + b₂, -b₂, c₁, c₁ - c₂, rfl,
      by rw [commPure_neg_mid, ← commPure_neg_right, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_mid, commPure_neg_right, neg_neg]⟩)
    (fun a b₁ b₂ c₁ c₂ ↦ Or.inr <| Or.inl ⟨a, b₁, b₁ - b₂, c₁ + c₂, -c₂, rfl,
      by rw [commPure_neg_right, ← commPure_neg_mid, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_mid, commPure_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b c₁ c₂ ↦ Or.inr <| Or.inr <| Or.inl ⟨a₁ + a₂, -a₂, b, c₁, c₁ - c₂, rfl,
      by rw [commPure_neg_left, ← commPure_neg_right, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_left, commPure_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b c₁ c₂ ↦ Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a₁, a₁ - a₂, b, c₁ + c₂, -c₂, rfl,
      by rw [commPure_neg_right, ← commPure_neg_left, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_left, commPure_neg_right, neg_neg]⟩)
    (fun a₁ a₂ b₁ b₂ c ↦ Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨a₁ + a₂, -a₂, b₁, b₁ - b₂, c, rfl,
      by rw [commPure_neg_left, ← commPure_neg_mid, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_left, commPure_neg_mid, neg_neg]⟩)
    (fun a₁ a₂ b₁ b₂ c ↦ Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨a₁, a₁ - a₂, b₁ + b₂, -b₂, c, rfl,
      by rw [commPure_neg_mid, ← commPure_neg_left, neg_sub], by simp,
      by rw [sub_sub_cancel_left, commPure_neg_left, commPure_neg_mid, neg_neg]⟩)

/-- `S'` is a commutative *flip* of `S` (Definition 3.3, `main.tex:318-321`). -/
def IsCommFlip {T : CommTensorSpace F U₁ U₂} (S S' : CommTensorScheme F T) : Prop :=
  ∃ t₁ t₂ x₁ x₂ R,
    IsCommFlipPair F t₁ t₂ x₁ x₂ ∧
    S.terms = t₁ ::ₘ t₂ ::ₘ R ∧
    S'.terms = x₁ ::ₘ x₂ ::ₘ R

/-- `IsCommFlip` is symmetric. -/
theorem IsCommFlip.symm {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    (h : IsCommFlip F S S') : IsCommFlip F S' S := by
  rcases h with ⟨t₁, t₂, x₁, x₂, R, hpair, hS, hS'⟩
  exact ⟨x₁, x₂, t₁, t₂, R, hpair.symm, hS', hS⟩

/-- Every commutative flip preserves rank. -/
theorem IsCommFlip.rank_eq {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    (h : IsCommFlip F S S') : S'.rank = S.rank := by
  rcases h with ⟨t₁, t₂, x₁, x₂, R, _, hS, hS'⟩
  simp [CommTensorScheme.rank, hS, hS']

/-- `S'` is a commutative *reduction* of `S` (Definition 3.3, `main.tex:318-321`). -/
def IsCommReduction {T : CommTensorSpace F U₁ U₂} (S S' : CommTensorScheme F T) : Prop :=
  ∃ (k : ℕ) (a b : Fin k → U₁) (c : Fin k → U₂) (aₜ bₜ : U₁) (cₜ : U₂) (α β : Fin k → F)
    (R : Multiset (CommTensorSpace F U₁ U₂)),
    (∀ i, aₜ = α i • a i) ∧
    bₜ = ∑ i, β i • b i ∧
    S.terms =
      commPure F aₜ bₜ cₜ ::ₘ
        (Finset.univ.val.map fun i ↦ commPure F (a i) (b i) (c i)) + R ∧
    S'.terms =
      (Finset.univ.val.map fun i ↦
        commPure F (a i) (b i) (c i + (α i * β i) • cₜ)) + R

/-- Every commutative reduction decreases rank by `1`. -/
theorem IsCommReduction.rank_eq {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    (h : IsCommReduction F S S') : S'.rank + 1 = S.rank := by
  rcases h with ⟨k, a, b, c, aₜ, bₜ, cₜ, α, β, R, _, _, hS, hS'⟩
  simp [CommTensorScheme.rank, hS, hS', add_assoc, add_comm, add_left_comm]

/-- A commutative scheme `S` is *reducible* if it admits a commutative reduction. -/
def IsCommReducible {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T) : Prop :=
  ∃ S', IsCommReduction F S S'

/-- Dropping a zero summand is a commutative reduction. -/
theorem isCommReduction_of_zero_cons {T : CommTensorSpace F U₁ U₂}
    {S S' : CommTensorScheme F T} (h : S.terms = 0 ::ₘ S'.terms) :
    IsCommReduction F S S' := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, 0, 0, 0, Fin.elim0, Fin.elim0, S'.terms,
    fun i ↦ Fin.elim0 i, by simp, ?_, ?_⟩
  · simpa using h
  · simp

/-- Pair-to-triple replacement for the commutative *plus* operation
(Definition 3.3, `main.tex:318-321`). -/
def IsCommPlusTriple (t₁ t₂ x₁ x₂ x₃ : CommTensorSpace F U₁ U₂) : Prop :=
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = commPure F a₁ b₁ c₁ ∧ t₂ = commPure F a₂ b₂ c₂ ∧
      x₁ = commPure F a₁ (b₁ + b₂) c₁ ∧ x₂ = commPure F (a₂ - a₁) b₂ c₂ ∧
      x₃ = commPure F a₁ b₂ (c₂ - c₁)) ∨
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = commPure F a₁ b₁ c₁ ∧ t₂ = commPure F a₂ b₂ c₂ ∧
      x₁ = commPure F a₁ b₁ (c₁ + c₂) ∧ x₂ = commPure F a₂ (b₂ - b₁) c₂ ∧
      x₃ = commPure F (a₂ - a₁) b₁ c₂) ∨
  (∃ a₁ a₂ b₁ b₂ c₁ c₂,
      t₁ = commPure F a₁ b₁ c₁ ∧ t₂ = commPure F a₂ b₂ c₂ ∧
      x₁ = commPure F (a₁ + a₂) b₁ c₁ ∧ x₂ = commPure F a₂ b₂ (c₂ - c₁) ∧
      x₃ = commPure F a₂ (b₂ - b₁) c₁)

/-- Every commutative plus triple preserves the tensor sum. -/
theorem IsCommPlusTriple.sum_eq {t₁ t₂ x₁ x₂ x₃ : CommTensorSpace F U₁ U₂}
    (h : IsCommPlusTriple F t₁ t₂ x₁ x₂ x₃) : x₁ + x₂ + x₃ = t₁ + t₂ := by
  rcases h with
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩
  · rw [commPure_add_mid, commPure_sub_left, commPure_sub_right]; abel
  · rw [commPure_add_right, commPure_sub_mid, commPure_sub_left]; abel
  · rw [commPure_add_left, commPure_sub_right, commPure_sub_mid]; abel

/-- `S'` is a commutative *plus* of `S` (Definition 3.3, `main.tex:318-321`). -/
def IsCommPlus {T : CommTensorSpace F U₁ U₂} (S S' : CommTensorScheme F T) : Prop :=
  ∃ t₁ t₂ x₁ x₂ x₃ R,
    IsCommPlusTriple F t₁ t₂ x₁ x₂ x₃ ∧
    S.terms = t₁ ::ₘ t₂ ::ₘ R ∧
    S'.terms = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R

/-- Every commutative plus increases rank by `1`. -/
theorem IsCommPlus.rank_eq {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    (h : IsCommPlus F S S') : S'.rank = S.rank + 1 := by
  rcases h with ⟨t₁, t₂, x₁, x₂, x₃, R, _, hS, hS'⟩
  simp [CommTensorScheme.rank, hS, hS']

/-- Directed edge relation of the *commutative adaptive flip graph*
(Definition 3.3, `main.tex:318-321`). -/
def CommAdaptiveFlipStep {T : CommTensorSpace F U₁ U₂}
    (S₁ S₂ : CommTensorScheme F T) : Prop :=
  IsCommFlip F S₁ S₂ ∨ IsCommPlus F S₁ S₂ ∨ IsCommReduction F S₁ S₂

/-- Underlying undirected graph of the commutative adaptive flip graph. -/
def commAdaptiveFlipGraph (T : CommTensorSpace F U₁ U₂) :
    SimpleGraph (CommTensorScheme F T) where
  Adj S₁ S₂ := S₁ ≠ S₂ ∧ (CommAdaptiveFlipStep F S₁ S₂ ∨ CommAdaptiveFlipStep F S₂ S₁)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Underlying undirected graph of the commutative adaptive `(l, m, n)` flip graph. -/
noncomputable abbrev commAdaptiveMatMulFlipGraph (l m n : ℕ) :
    SimpleGraph (CommMatMulScheme F l m n) :=
  commAdaptiveFlipGraph F (commMatMulTensor F l m n)

/-- Construct a commutative flip edge from a flip pair matching two terms of `S`. -/
theorem isCommFlip_of_pair {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    {t₁ t₂ x₁ x₂ : CommTensorSpace F U₁ U₂} {R : Multiset (CommTensorSpace F U₁ U₂)}
    (hpair : IsCommFlipPair F t₁ t₂ x₁ x₂) (hS : S.terms = t₁ ::ₘ t₂ ::ₘ R)
    (hS' : S'.terms = x₁ ::ₘ x₂ ::ₘ R) : IsCommFlip F S S' :=
  ⟨t₁, t₂, x₁, x₂, R, hpair, hS, hS'⟩

/-- Construct a commutative plus edge from a plus triple matching two terms of `S`. -/
theorem isCommPlus_of_triple {T : CommTensorSpace F U₁ U₂} {S S' : CommTensorScheme F T}
    {t₁ t₂ x₁ x₂ x₃ : CommTensorSpace F U₁ U₂} {R : Multiset (CommTensorSpace F U₁ U₂)}
    (htriple : IsCommPlusTriple F t₁ t₂ x₁ x₂ x₃) (hS : S.terms = t₁ ::ₘ t₂ ::ₘ R)
    (hS' : S'.terms = x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R) : IsCommPlus F S S' :=
  ⟨t₁, t₂, x₁, x₂, x₃, R, htriple, hS, hS'⟩

/-- `CommAdaptiveFlipStep` holds for any commutative flip. -/
theorem commAdaptiveFlipStep_of_flip {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : IsCommFlip F S₁ S₂) :
    CommAdaptiveFlipStep F S₁ S₂ :=
  Or.inl h

/-- `CommAdaptiveFlipStep` holds for any commutative plus. -/
theorem commAdaptiveFlipStep_of_plus {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : IsCommPlus F S₁ S₂) :
    CommAdaptiveFlipStep F S₁ S₂ :=
  Or.inr (Or.inl h)

/-- `CommAdaptiveFlipStep` holds for any commutative reduction. -/
theorem commAdaptiveFlipStep_of_reduction {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : IsCommReduction F S₁ S₂) :
    CommAdaptiveFlipStep F S₁ S₂ :=
  Or.inr (Or.inr h)

/-- Destructor for `CommAdaptiveFlipStep`. -/
theorem CommAdaptiveFlipStep.cases {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : CommAdaptiveFlipStep F S₁ S₂) :
    IsCommFlip F S₁ S₂ ∨ IsCommPlus F S₁ S₂ ∨ IsCommReduction F S₁ S₂ :=
  h

/-- Reachability in `commAdaptiveFlipGraph` from a directed commutative adaptive flip step. -/
theorem commAdaptiveFlipGraph_reachable_of_step {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : CommAdaptiveFlipStep F S₁ S₂) :
    (commAdaptiveFlipGraph F T).Reachable S₁ S₂ := by
  by_cases heq : S₁ = S₂
  · subst heq; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨heq, Or.inl h⟩

/-- Any commutative scheme admitting a flip has `2 ≤ S.rank`. -/
theorem IsCommFlip.two_le_rank {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : IsCommFlip F S₁ S₂) : 2 ≤ S₁.rank := by
  rcases h with ⟨t₁, t₂, _, _, R, _, hS, _⟩
  rw [CommTensorScheme.rank_eq_card, hS]
  simp

/-- Any commutative scheme admitting a plus step has `2 ≤ S.rank`. -/
theorem IsCommPlus.two_le_rank {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : IsCommPlus F S₁ S₂) : 2 ≤ S₁.rank := by
  rcases h with ⟨t₁, t₂, _, _, _, R, _, hS, _⟩
  rw [CommTensorScheme.rank_eq_card, hS]
  simp

/-- Commutative flip pair with shared first factor, adding in the second and subtracting in the
third. -/
theorem isCommFlipPair_first_addMid (a b₁ b₂ : U₁) (c₁ c₂ : U₂) :
    IsCommFlipPair F (commPure F a b₁ c₁) (commPure F a b₂ c₂)
      (commPure F a (b₁ + b₂) c₁) (commPure F a b₂ (c₂ - c₁)) :=
  Or.inl ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩

/-- Commutative flip pair with shared first factor, adding in the third and subtracting in the
second. -/
theorem isCommFlipPair_first_addRight (a b₁ b₂ : U₁) (c₁ c₂ : U₂) :
    IsCommFlipPair F (commPure F a b₁ c₁) (commPure F a b₂ c₂)
      (commPure F a b₁ (c₁ + c₂)) (commPure F a (b₂ - b₁) c₂) :=
  Or.inr (Or.inl ⟨a, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl⟩)

/-- Commutative flip pair with shared second factor, adding in the first and subtracting in the
third. -/
theorem isCommFlipPair_mid_addLeft (a₁ a₂ b : U₁) (c₁ c₂ : U₂) :
    IsCommFlipPair F (commPure F a₁ b c₁) (commPure F a₂ b c₂)
      (commPure F (a₁ + a₂) b c₁) (commPure F a₂ b (c₂ - c₁)) :=
  Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩))

/-- Commutative flip pair with shared second factor, adding in the third and subtracting in the
first. -/
theorem isCommFlipPair_mid_addRight (a₁ a₂ b : U₁) (c₁ c₂ : U₂) :
    IsCommFlipPair F (commPure F a₁ b c₁) (commPure F a₂ b c₂)
      (commPure F a₁ b (c₁ + c₂)) (commPure F (a₂ - a₁) b c₂) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b, c₁, c₂, rfl, rfl, rfl, rfl⟩)))

/-- Commutative flip pair with shared third factor, adding in the first and subtracting in the
second. -/
theorem isCommFlipPair_right_addLeft (a₁ a₂ b₁ b₂ : U₁) (c : U₂) :
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F (a₁ + a₂) b₁ c) (commPure F a₂ (b₂ - b₁) c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩))))

/-- Commutative flip pair with shared third factor, adding in the second and subtracting in the
first. -/
theorem isCommFlipPair_right_addMid (a₁ a₂ b₁ b₂ : U₁) (c : U₂) :
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F a₁ (b₁ + b₂) c) (commPure F (a₂ - a₁) b₂ c) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, c, rfl, rfl, rfl, rfl⟩))))

/-- First variant of `IsCommPlusTriple` (Definition 3.3, `main.tex:318-321`). -/
theorem isCommPlusTriple_variant1 (a₁ a₂ b₁ b₂ : U₁) (c₁ c₂ : U₂) :
    IsCommPlusTriple F (commPure F a₁ b₁ c₁) (commPure F a₂ b₂ c₂)
      (commPure F a₁ (b₁ + b₂) c₁) (commPure F (a₂ - a₁) b₂ c₂)
      (commPure F a₁ b₂ (c₂ - c₁)) :=
  Or.inl ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩

/-- Second variant of `IsCommPlusTriple` (Definition 3.3, `main.tex:318-321`). -/
theorem isCommPlusTriple_variant2 (a₁ a₂ b₁ b₂ : U₁) (c₁ c₂ : U₂) :
    IsCommPlusTriple F (commPure F a₁ b₁ c₁) (commPure F a₂ b₂ c₂)
      (commPure F a₁ b₁ (c₁ + c₂)) (commPure F a₂ (b₂ - b₁) c₂)
      (commPure F (a₂ - a₁) b₁ c₂) :=
  Or.inr (Or.inl ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩)

/-- Third variant of `IsCommPlusTriple` (Definition 3.3, `main.tex:318-321`). -/
theorem isCommPlusTriple_variant3 (a₁ a₂ b₁ b₂ : U₁) (c₁ c₂ : U₂) :
    IsCommPlusTriple F (commPure F a₁ b₁ c₁) (commPure F a₂ b₂ c₂)
      (commPure F (a₁ + a₂) b₁ c₁) (commPure F a₂ b₂ (c₂ - c₁))
      (commPure F a₂ (b₂ - b₁) c₁) :=
  Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, rfl, rfl, rfl⟩)

/-- The zero commutative tensor has commutative rank `0`. -/
@[simp]
theorem commTensorRank_zero : commTensorRank F (0 : CommTensorSpace F U₁ U₂) = 0 :=
  Nat.eq_zero_of_le_zero <| (commTensorRank_le_iff F).2 ⟨Fin.elim0, fun p ↦ Fin.elim0 p, by simp⟩

/-- A commutative tensor has rank `0` if and only if it is `0`. -/
@[simp]
theorem commTensorRank_eq_zero_iff {T : CommTensorSpace F U₁ U₂} :
    commTensorRank F T = 0 ↔ T = 0 := by
  constructor
  · intro h
    rcases exists_commRankOne_sum_eq_rank F T with ⟨t, _, hsum⟩
    rw [← hsum]
    have hempty : IsEmpty (Fin (commTensorRank F T)) := by rw [h]; infer_instance
    exact Finset.sum_eq_zero fun p _ ↦ hempty.elim p
  · rintro rfl
    exact commTensorRank_zero F

/-- Scalar multiples of commutative rank-one tensors are rank one. -/
theorem IsCommRankOne.smul {t : CommTensorSpace F U₁ U₂} (ht : IsCommRankOne F t) (r : F) :
    IsCommRankOne F (r • t) := by
  rcases ht with ⟨a, b, c, rfl⟩
  exact ⟨r • a, b, c, (commPure_smul_left F r a b c).symm⟩

end CommutativeTensor

end Papers.arxiv_2506_22113
