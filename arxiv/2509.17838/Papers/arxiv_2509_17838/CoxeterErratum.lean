module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghavendra N. Bhat, Cristian Cobeli, Shuta
   Iwai, Zimeng Ye, Alexandru Zaharescu, "Twisted aughts of alternating involutions",
   arXiv:2509.17838, https://arxiv.org/abs/2509.17838v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.Tactic.FinCases

/-!
# Section 5 Coxeter-Group Analysis and Star-Transposition Presentation

Formalization of the Coxeter-group analysis in Section 5 (`SectionIsomorphismMS`, lines
2026–2168) of Bhat, Cobeli, Iwai, Ye, and Zaharescu, *Twisted aughts of alternating involutions*
(`arXiv:2509.17838v1`).

## Source correspondence

* `completeCoxeterMatrix n`: Coxeter matrix $(m_{jk})$ with $m_{jj} = 1$ and $m_{jk} = 3$ for
  $j \neq k$ (`SectionIsomorphismMS`, lines 2032–2035).
* `starSwap n j`: star transposition $(0, j + 1)$ on `Fin (n + 1)` (`eqUP`, `eqUPd`).
* `symmCoxeterSystemA n`: canonical type-$A_n$ Coxeter system on `Equiv.Perm (Fin (n + 1))`.
* `completeCoxeterMatrix_two_eq_A`, `completeCoxeterMatrix_two_mulEquiv`: for $n = 2$,
  `completeCoxeterMatrix 2 = CoxeterMatrix.A 2` and `(completeCoxeterMatrix 2).Group ≃* S_3`.
* `starPresentationRelators n`, `presentedStarPresentationEquiv n`: repaired star-transposition
  presentation of `Equiv.Perm (Fin (n + 1))` for all `n : ℕ`.

## Formalization Notes

In `arXiv:2509.17838v1`, Section 5 (`SectionIsomorphismMS`, lines 2026–2168) asserts via
presentations (`eqUP`, `eqUPd`, `eqIsomorphismCD`, `TheoremIsomorphism`) that $(m_{jk})$
(`completeCoxeterMatrix n`) presents $S_{n+1}$ for all $n \ge 2$. While star transpositions
satisfy $s_j^2 = 1$ and $(s_j s_k)^3 = 1$, for $n \ge 3$ the diagram of `completeCoxeterMatrix n`
is $K_n$, which contains the affine triangle $\widetilde{A}_2$:
* `affineQuotientHom n` maps `(completeCoxeterMatrix n).Group` onto an $\widetilde{A}_2$
  affine action on $\mathbb{Z}^3$ where `s₂ * (s₀ * s₁ * s₀)` translates by `(1, 0, -1)`
  (`affineTranslation_pow_zero`), proving `Infinite (completeCoxeterMatrix n).Group`
  (`completeCoxeterMatrix_infinite`) and `¬ Nonempty ((completeCoxeterMatrix n).Group ≃* S_{n+1})`
  (`not_nonempty_completeCoxeterMatrix_mulEquiv_perm`).
* For `3 ≤ n`, `((s₀ * s₁ * s₀) * s₂) ^ 2 ≠ 1` in `(completeCoxeterMatrix n).Group`
  (`simple_braid_mul_simple_sq_ne_one`), whereas `starSwap` satisfies this commuting relation
  (`starSwap_comm_rel`). Adjoining `((s_i s_j s_i) * s_k) ^ 2` gives a valid presentation of
  `Equiv.Perm (Fin (n + 1))` for all `n : ℕ` (`presentedStarPresentationEquiv`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_17838

/-! ### Complete-Graph Coxeter Matrix `(m_{jk})` -/

/-- The complete-graph Coxeter matrix $(m_{jk})$ of Section 5 (`1` on diagonal, `3` off). -/
def completeCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦ if i = j then 1 else 3
  isSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

/-- Defining matrix equation for `completeCoxeterMatrix`. -/
theorem completeCoxeterMatrix_def (n : ℕ) :
    (completeCoxeterMatrix n).M = Matrix.of fun i j : Fin n ↦ if i = j then 1 else 3 := (rfl)

/-- Entrywise evaluation of `completeCoxeterMatrix`. -/
@[simp] theorem completeCoxeterMatrix_apply (n : ℕ) (i j : Fin n) :
    completeCoxeterMatrix n i j = if i = j then 1 else 3 := (rfl)

/-! ### Affine Reflection Quotient and Infiniteness for `n ≥ 3` -/

/-- The affine reflection $T_0(x, y, z) = (y, x, z)$ on $\mathbb{Z}^3$. -/
def affineRefl0 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Evaluation of `affineRefl0` on coordinates. -/
@[simp] theorem affineRefl0_apply (x y z : ℤ) : affineRefl0 (x, y, z) = (y, x, z) := (rfl)

/-- The affine reflection $T_1(x, y, z) = (x, z, y)$ on $\mathbb{Z}^3$. -/
def affineRefl1 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl

/-- Evaluation of `affineRefl1` on coordinates. -/
@[simp] theorem affineRefl1_apply (x y z : ℤ) : affineRefl1 (x, y, z) = (x, z, y) := (rfl)

/-- The affine reflection $T_2(x, y, z) = (z + 1, y, x - 1)$ on $\mathbb{Z}^3$. -/
def affineRefl2 : Equiv.Perm (ℤ × ℤ × ℤ) where
  toFun p := (p.2.2 + 1, p.2.1, p.1 - 1)
  invFun p := (p.2.2 + 1, p.2.1, p.1 - 1)
  left_inv := fun ⟨x, y, z⟩ ↦ by ext <;> dsimp <;> omega
  right_inv := fun ⟨x, y, z⟩ ↦ by ext <;> dsimp <;> omega

/-- Evaluation of `affineRefl2` on coordinates. -/
@[simp] theorem affineRefl2_apply (x y z : ℤ) :
    affineRefl2 (x, y, z) = (z + 1, y, x - 1) := (rfl)

/-- `affineRefl0` is an involution. -/
@[simp] theorem affineRefl0_sq : affineRefl0 ^ 2 = 1 := by ext ⟨x, y, z⟩ <;> simp [pow_two]

/-- `affineRefl1` is an involution. -/
@[simp] theorem affineRefl1_sq : affineRefl1 ^ 2 = 1 := by ext ⟨x, y, z⟩ <;> simp [pow_two]

/-- `affineRefl2` is an involution. -/
@[simp] theorem affineRefl2_sq : affineRefl2 ^ 2 = 1 := by ext ⟨x, y, z⟩ <;> simp [pow_two]

/-- Assignment of `Fin n` generators to `T₀, T₁, T₂`, sending `0 ↦ T₀`, `1 ↦ T₁`, `j ≥ 2 ↦ T₂`. -/
def affineRefl {n : ℕ} (j : Fin n) : Equiv.Perm (ℤ × ℤ × ℤ) :=
  if (j : ℕ) = 0 then affineRefl0 else if (j : ℕ) = 1 then affineRefl1 else affineRefl2

/-- Defining equation for `affineRefl`. -/
theorem affineRefl_def {n : ℕ} (j : Fin n) : affineRefl j =
    if (j : ℕ) = 0 then affineRefl0 else if (j : ℕ) = 1 then affineRefl1 else affineRefl2 :=
  (rfl)

private theorem affineRefl_mul_self (a : Fin 3) :
    let T : Fin 3 → Equiv.Perm (ℤ × ℤ × ℤ) := ![affineRefl0, affineRefl1, affineRefl2]
    T a * T a = 1 := by
  fin_cases a <;> simp [← pow_two]

private theorem affineRefl_mul_pow_three (a b : Fin 3) :
    let T : Fin 3 → Equiv.Perm (ℤ × ℤ × ℤ) := ![affineRefl0, affineRefl1, affineRefl2]
    (T a * T b) ^ 3 = 1 := by
  fin_cases a <;> fin_cases b <;> (ext ⟨x, y, z⟩ <;> simp [pow_succ, Equiv.Perm.mul_apply])

/-- `affineRefl` satisfies the Coxeter relations of `completeCoxeterMatrix n`. -/
theorem affineRefl_isLiftable (n : ℕ) :
    (completeCoxeterMatrix n).IsLiftable (affineRefl (n := n)) := fun i j ↦ by
    let T : Fin 3 → Equiv.Perm (ℤ × ℤ × ℤ) := ![affineRefl0, affineRefl1, affineRefl2]
    let idx : Fin n → Fin 3 := fun k ↦ if (k : ℕ) = 0 then 0 else if (k : ℕ) = 1 then 1 else 2
    have hT : ∀ k : Fin n, affineRefl k = T (idx k) := fun k ↦ by
      rw [affineRefl_def]; dsimp only [idx]; split_ifs <;> rfl
    rw [hT i, hT j, completeCoxeterMatrix_apply]
    split_ifs with hij
    · rw [hij, pow_one]; exact affineRefl_mul_self (idx j)
    · exact affineRefl_mul_pow_three (idx i) (idx j)

/-- Quotient homomorphism `(completeCoxeterMatrix n).Group →* Equiv.Perm (ℤ × ℤ × ℤ)`. -/
noncomputable def affineQuotientHom (n : ℕ) :
    (completeCoxeterMatrix n).Group →* Equiv.Perm (ℤ × ℤ × ℤ) :=
  (completeCoxeterMatrix n).toCoxeterSystem.lift ⟨affineRefl, affineRefl_isLiftable n⟩

/-- Image of a simple reflection under `affineQuotientHom`. -/
@[simp] theorem affineQuotientHom_simple (n : ℕ) (j : Fin n) :
    affineQuotientHom n ((completeCoxeterMatrix n).simple j) = affineRefl j :=
  CoxeterSystem.lift_apply_simple _ (affineRefl_isLiftable n) j

/-- The translation `T₂ * (T₀ * T₁ * T₀)` shifts `(x, y, z)` by `(1, 0, -1)`. -/
theorem affineTranslation_apply (x y z : ℤ) :
    (affineRefl2 * (affineRefl0 * affineRefl1 * affineRefl0)) (x, y, z) = (x + 1, y, z - 1) := by
  simp [Equiv.Perm.mul_apply]

/-- Iterating `T₂ * (T₀ * T₁ * T₀)` `k` times shifts `(x, y, z)` by `(k, 0, -k)`. -/
theorem affineTranslation_pow_apply (k : ℕ) (x y z : ℤ) :
    ((affineRefl2 * (affineRefl0 * affineRefl1 * affineRefl0)) ^ k) (x, y, z) =
      (x + k, y, z - k) := by
  induction k generalizing x y z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, affineTranslation_apply, ih (x + 1) y (z - 1),
      Nat.cast_succ]
    simp only [Prod.mk.injEq, true_and]; exact ⟨by omega, by omega⟩

/-- Evaluating `(T₂ * (T₀ * T₁ * T₀)) ^ k` at `(0, 0, 0)` yields `(k, 0, -k)`. -/
theorem affineTranslation_pow_zero (k : ℕ) :
    ((affineRefl2 * (affineRefl0 * affineRefl1 * affineRefl0)) ^ k) (0, 0, 0) =
      ((k : ℤ), 0, -(k : ℤ)) := by
  simpa using affineTranslation_pow_apply k 0 0 0

private theorem affineRefl_fin_eq {n : ℕ} (hn : 3 ≤ n) :
    affineRefl (⟨0, by omega⟩ : Fin n) = affineRefl0 ∧
      affineRefl (⟨1, by omega⟩ : Fin n) = affineRefl1 ∧
      affineRefl (⟨2, by omega⟩ : Fin n) = affineRefl2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [affineRefl_def]

/-- For every `n ≥ 3`, `(completeCoxeterMatrix n).Group` is infinite. -/
theorem completeCoxeterMatrix_infinite {n : ℕ} (hn : 3 ≤ n) :
    Infinite (completeCoxeterMatrix n).Group := by
  let f : ℕ → (completeCoxeterMatrix n).Group := fun k ↦
    ((completeCoxeterMatrix n).simple ⟨2, by omega⟩ *
      ((completeCoxeterMatrix n).simple ⟨0, by omega⟩ *
        (completeCoxeterMatrix n).simple ⟨1, by omega⟩ *
        (completeCoxeterMatrix n).simple ⟨0, by omega⟩)) ^ k
  refine Infinite.of_injective f fun k₁ k₂ hk ↦ ?_
  obtain ⟨h0, h1, h2⟩ := affineRefl_fin_eq hn
  have himg := congrArg (fun g ↦ affineQuotientHom n g (0, 0, 0)) hk
  simp only [f, map_pow, map_mul, affineQuotientHom_simple, h0, h1, h2,
    affineTranslation_pow_zero] at himg
  exact Int.ofNat.inj (congrArg Prod.fst himg)

/-- For every `n ≥ 3`, `((s₀ * s₁ * s₀) * s₂) ^ 2 ≠ 1` in `(completeCoxeterMatrix n).Group`. -/
theorem simple_braid_mul_simple_sq_ne_one {n : ℕ} (hn : 3 ≤ n) :
    (((completeCoxeterMatrix n).simple ⟨0, by omega⟩ *
        (completeCoxeterMatrix n).simple ⟨1, by omega⟩ *
        (completeCoxeterMatrix n).simple ⟨0, by omega⟩) *
      (completeCoxeterMatrix n).simple ⟨2, by omega⟩) ^ 2 ≠ 1 := by
  intro h
  obtain ⟨h0, h1, h2⟩ := affineRefl_fin_eq hn
  have himg := congrArg (fun g ↦ affineQuotientHom n g (0, 0, 0)) h
  simp only [map_pow, map_mul, map_one, affineQuotientHom_simple, h0, h1, h2,
    Equiv.Perm.coe_one, id_eq] at himg
  simp [pow_two, Equiv.Perm.mul_apply] at himg

/-- For every `n ≥ 3`, `(completeCoxeterMatrix n).Group` is not isomorphic to `S_{n+1}`. -/
theorem not_nonempty_completeCoxeterMatrix_mulEquiv_perm {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty ((completeCoxeterMatrix n).Group ≃* Equiv.Perm (Fin (n + 1))) := by
  rintro ⟨e⟩
  have : Infinite (completeCoxeterMatrix n).Group := completeCoxeterMatrix_infinite hn
  have : Finite (completeCoxeterMatrix n).Group := Finite.of_equiv _ e.symm.toEquiv
  exact not_finite (completeCoxeterMatrix n).Group

/-! ### Star Transpositions, Type-`A` Coxeter System, and the Finite `n = 2` Case -/

/-- The star transposition `(0, j + 1)` in `Equiv.Perm (Fin (n + 1))`. -/
def starSwap (n : ℕ) (j : Fin n) : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j.succ

/-- Defining equation for `starSwap`. -/
theorem starSwap_def (n : ℕ) (j : Fin n) : starSwap n j = Equiv.swap 0 j.succ := (rfl)

/-- Every star transposition is an involution. -/
@[simp] theorem starSwap_mul_self (n : ℕ) (j : Fin n) : starSwap n j * starSwap n j = 1 :=
  Equiv.swap_mul_self 0 j.succ

/-- Every star transposition squares to `1`. -/
@[simp] theorem starSwap_sq (n : ℕ) (j : Fin n) : starSwap n j ^ 2 = 1 := by
  rw [pow_two, starSwap_mul_self]

private theorem swap_mul_swap_mul_swap {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

/-- Conjugating `starSwap n j` by `starSwap n i` (`i ≠ j`) gives `(i + 1, j + 1)`. -/
theorem starSwap_braid {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    starSwap n i * starSwap n j * starSwap n i = Equiv.swap i.succ j.succ := by
  rw [starSwap_def, starSwap_def, Equiv.swap_comm 0 i.succ]
  exact swap_mul_swap_mul_swap (Fin.succ_ne_zero i) (Fin.succ_ne_zero j).symm
    (fun h ↦ hij (Fin.succ_inj.mp h))

/-- Any two star transpositions have product of exponent `3`. -/
theorem starSwap_mul_pow_three (n : ℕ) (i j : Fin n) : (starSwap n i * starSwap n j) ^ 3 = 1 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have h2 : starSwap n j * starSwap n i * starSwap n j = Equiv.swap i.succ j.succ := by
      rw [starSwap_braid hij.symm, Equiv.swap_comm]
    have h3 : (starSwap n i * starSwap n j) ^ 3 = (starSwap n i * starSwap n j * starSwap n i) *
        (starSwap n j * starSwap n i * starSwap n j) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h3, starSwap_braid hij, h2, Equiv.swap_mul_self]

/-- For pairwise distinct `i, j, k : Fin n`, the product
`(starSwap n i * starSwap n j * starSwap n i) * starSwap n k` squares to `1`. -/
theorem starSwap_comm_rel {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ((starSwap n i * starSwap n j * starSwap n i) * starSwap n k) ^ 2 = 1 := by
  rw [starSwap_braid hij, starSwap_def]
  have hnodup : [i.succ, j.succ, 0, k.succ].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, and_true,
      not_or, not_false_eq_true]
    refine ⟨⟨fun h ↦ hij (Fin.succ_inj.mp h), Fin.succ_ne_zero i,
      fun h ↦ hik (Fin.succ_inj.mp h)⟩,
      ⟨Fin.succ_ne_zero j, fun h ↦ hjk (Fin.succ_inj.mp h)⟩, (Fin.succ_ne_zero k).symm⟩
  have hcomm : Commute (Equiv.swap i.succ j.succ) (Equiv.swap 0 k.succ) :=
    (Equiv.Perm.disjoint_swap_swap hnodup).commute
  rw [pow_two, mul_assoc, ← mul_assoc (Equiv.swap 0 k.succ), ← hcomm.eq, mul_assoc,
    Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

/-- The canonical type-`A_n` Coxeter system on `Equiv.Perm (Fin (n + 1))`. -/
noncomputable def symmCoxeterSystemA (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.A n) (Equiv.Perm (Fin (n + 1))) :=
  TauCeti.permCoxeterSystem (n + 1)

/-- Defining equation for `symmCoxeterSystemA`. -/
theorem symmCoxeterSystemA_def (n : ℕ) :
    symmCoxeterSystemA n = TauCeti.permCoxeterSystem (n + 1) := (rfl)

/-- The simple reflections of `symmCoxeterSystemA n` are the adjacent transpositions. -/
@[simp] theorem symmCoxeterSystemA_simple (n : ℕ) (i : Fin n) :
    (symmCoxeterSystemA n).simple i = TauCeti.BraidGroup.transposition (n := n + 1) i :=
  TauCeti.permCoxeterSystem_simple (n := n + 1) i

/-- For `n = 2`, the complete-graph Coxeter matrix coincides with `CoxeterMatrix.A 2`. -/
theorem completeCoxeterMatrix_two_eq_A : completeCoxeterMatrix 2 = CoxeterMatrix.A 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def coxeterGroupEquivOfEq {B : Type*} {M₁ M₂ : CoxeterMatrix B} (h : M₁ = M₂) :
    M₁.Group ≃* M₂.Group := by cases h; exact MulEquiv.refl _

private theorem coxeterGroupEquivOfEq_simple {B : Type*} {M₁ M₂ : CoxeterMatrix B} (h : M₁ = M₂)
    (j : B) : coxeterGroupEquivOfEq h (M₁.simple j) = M₂.simple j := by cases h; rfl

/-- Isomorphism `(completeCoxeterMatrix 2).Group ≃* Equiv.Perm (Fin 3)` sending `simple j` to
`starSwap 2 j`. -/
noncomputable def completeCoxeterMatrix_two_mulEquiv :
    (completeCoxeterMatrix 2).Group ≃* Equiv.Perm (Fin 3) :=
  (coxeterGroupEquivOfEq completeCoxeterMatrix_two_eq_A).trans
    ((symmCoxeterSystemA 2).mulEquiv.symm.trans (MulAut.conj (Equiv.swap (0 : Fin 3) 1)))

/-- `completeCoxeterMatrix_two_mulEquiv` maps `simple j` to `starSwap 2 j`. -/
@[simp] theorem completeCoxeterMatrix_two_mulEquiv_simple (j : Fin 2) :
    completeCoxeterMatrix_two_mulEquiv ((completeCoxeterMatrix 2).simple j) = starSwap 2 j := by
  rw [completeCoxeterMatrix_two_mulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    coxeterGroupEquivOfEq_simple]
  have hsimple : (symmCoxeterSystemA 2).mulEquiv.symm ((CoxeterMatrix.A 2).simple j) =
      TauCeti.BraidGroup.transposition (n := 3) j := symmCoxeterSystemA_simple 2 j
  rw [hsimple]
  change Equiv.swap (0 : Fin 3) 1 * TauCeti.BraidGroup.transposition (n := 3) j *
      (Equiv.swap (0 : Fin 3) 1)⁻¹ = starSwap 2 j
  rw [TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ, starSwap_def]
  fin_cases j <;> (ext x; fin_cases x <;> decide)

/-- For `n = 2`, `(completeCoxeterMatrix 2).Group` has cardinality `6`. -/
theorem natCard_completeCoxeterMatrix_two : Nat.card (completeCoxeterMatrix 2).Group = 6 := by
  rw [Nat.card_congr completeCoxeterMatrix_two_mulEquiv.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ### Repaired Star-Transposition Presentation of `S_{n+1}` -/

/-- The repaired relator set for `Equiv.Perm (Fin (n + 1))` in the star generators
`s j = (0, j + 1)`, adjoining `((s i * s j * s i) * s k) ^ 2` for pairwise distinct `i, j, k`
to `(completeCoxeterMatrix n).relationsSet`. -/
def starPresentationRelators (n : ℕ) : Set (FreeGroup (Fin n)) :=
  (completeCoxeterMatrix n).relationsSet ∪
    {r | ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      r = ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) * FreeGroup.of k) ^ 2}

/-- Defining equation for `starPresentationRelators`. -/
theorem starPresentationRelators_def (n : ℕ) : starPresentationRelators n =
    (completeCoxeterMatrix n).relationsSet ∪
      {r | ∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        r = ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) * FreeGroup.of k) ^ 2} := (rfl)

private abbrev starGen {n : ℕ} (i : Fin n) : PresentedGroup (starPresentationRelators n) :=
  PresentedGroup.of i

private theorem starGen_mul_self (n : ℕ) (i : Fin n) : starGen i * starGen i = 1 := by
  have hmem : (FreeGroup.of i * FreeGroup.of i) ^ 1 ∈ starPresentationRelators n :=
    Or.inl ⟨(i, i), by simp [CoxeterMatrix.relation]⟩
  simpa [starGen, PresentedGroup.of] using PresentedGroup.one_of_mem hmem

private theorem starGen_mul_pow_three {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (starGen i * starGen j) ^ 3 = 1 := by
  have hmem : (FreeGroup.of i * FreeGroup.of j) ^ 3 ∈ starPresentationRelators n :=
    Or.inl ⟨(i, j), by simp [CoxeterMatrix.relation, hij]⟩
  simpa [starGen, PresentedGroup.of] using PresentedGroup.one_of_mem hmem

private theorem conj_mul_self {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) : (a * b * a) * (a * b * a) = 1 := by
  simp only [mul_assoc]
  rw [← mul_assoc a a (b * a), ha, one_mul, ← mul_assoc b b a, hb, one_mul, ha]

private theorem conj_pow_of_invol {G : Type*} [Group G] {a : G} (ha : a * a = 1)
    (b : G) (m : ℕ) : (a * b * a) ^ m = a * b ^ m * a := by
  induction m with
  | zero => simp [ha]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]; rw [← mul_assoc a a (b * a), ha, one_mul]

private theorem starGen_braid {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    starGen i * starGen j * starGen i = starGen j * starGen i * starGen j := by
  have h1 : (starGen i * starGen j * starGen i) * (starGen j * starGen i * starGen j) = 1 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using starGen_mul_pow_three hij
  have h2 := conj_mul_self (starGen_mul_self n j) (starGen_mul_self n i)
  rw [← mul_one (starGen i * starGen j * starGen i), ← h2,
    ← mul_assoc (starGen i * starGen j * starGen i), h1, one_mul]

private theorem mul_comm_of_involutions {G : Type*} [Group G] {u v : G}
    (hu : u * u = 1) (hv : v * v = 1) (huv : (u * v) ^ 2 = 1) : u * v = v * u := by
  have huv' : (u * v) * (u * v) = 1 := by simpa [pow_two] using huv
  have hvu : (v * u) * (u * v) = 1 := by rw [mul_assoc v u, ← mul_assoc u u, hu, one_mul, hv]
  rw [← one_mul (u * v), ← hvu, mul_assoc, huv', mul_one]

private theorem mul_pow_two_of_commute_involutions {G : Type*} [Group G] {u v : G}
    (hu : u * u = 1) (hv : v * v = 1) (hcomm : u * v = v * u) : (u * v) ^ 2 = 1 := by
  rw [pow_two, mul_assoc u v, ← mul_assoc v u v, ← hcomm]; simp only [mul_assoc]
  rw [← mul_assoc u u (v * v), hu, one_mul, hv]

private theorem starGen_comm_rel {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (starGen i * starGen j * starGen i) * starGen k =
      starGen k * (starGen i * starGen j * starGen i) := by
  have hmem : ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) * FreeGroup.of k) ^ 2 ∈
      starPresentationRelators n := Or.inr ⟨i, j, k, hij, hjk, hik, rfl⟩
  have hsq : ((starGen i * starGen j * starGen i) * starGen k) ^ 2 = 1 := by
    simpa [starGen, PresentedGroup.of] using PresentedGroup.one_of_mem hmem
  exact mul_comm_of_involutions (conj_mul_self (starGen_mul_self n i) (starGen_mul_self n j))
    (starGen_mul_self n k) hsq

/-- Forward homomorphism `PresentedGroup (starPresentationRelators n) →* Equiv.Perm (Fin (n + 1))`
mapping `PresentedGroup.of j` to `starSwap n j`. -/
def starPresentationToPerm (n : ℕ) :
    PresentedGroup (starPresentationRelators n) →* Equiv.Perm (Fin (n + 1)) :=
  PresentedGroup.toGroup (f := starSwap n) fun r hr ↦ by
    rcases hr with ⟨⟨i, j⟩, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
    · simp only [Function.uncurry, CoxeterMatrix.relation, map_pow, map_mul,
        FreeGroup.lift_apply_of, completeCoxeterMatrix_apply]
      split_ifs with hij
      · rw [hij, pow_one, starSwap_mul_self]
      · exact starSwap_mul_pow_three n i j
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]; exact starSwap_comm_rel hij hjk hik

/-- Image of a generator under `starPresentationToPerm`. -/
@[simp] theorem starPresentationToPerm_of (n : ℕ) (j : Fin n) :
    starPresentationToPerm n (PresentedGroup.of j) = starSwap n j :=
  PresentedGroup.toGroup.of _

private def starAdjGen (n : ℕ) (j : Fin n) : PresentedGroup (starPresentationRelators n) :=
  if (j : ℕ) = 0 then starGen j
  else starGen ⟨(j : ℕ) - 1, by omega⟩ * starGen j * starGen ⟨(j : ℕ) - 1, by omega⟩

private theorem starAdjGen_zero {n : ℕ} {j : Fin n} (hj : (j : ℕ) = 0) :
    starAdjGen n j = starGen j := by simp [starAdjGen, hj]

private theorem starAdjGen_pos {n : ℕ} {j : Fin n} (hj : 0 < (j : ℕ)) :
    starAdjGen n j =
      starGen ⟨(j : ℕ) - 1, by omega⟩ * starGen j * starGen ⟨(j : ℕ) - 1, by omega⟩ := by
  have hne : (j : ℕ) ≠ 0 := Nat.ne_of_gt hj
  simp [starAdjGen, hne]

private theorem starAdjGen_mul_self (n : ℕ) (j : Fin n) :
    starAdjGen n j * starAdjGen n j = 1 := by
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [starAdjGen_zero hj, starGen_mul_self]
  · rw [starAdjGen_pos hj]; exact conj_mul_self (starGen_mul_self n _) (starGen_mul_self n j)

private theorem starAdjGen_inv (n : ℕ) (j : Fin n) : (starAdjGen n j)⁻¹ = starAdjGen n j :=
  inv_eq_of_mul_eq_one_right (starAdjGen_mul_self n j)

private theorem starAdjGen_adj_pow_three {n : ℕ} {i j : Fin n} (h : (i : ℕ) + 1 = j) :
    (starAdjGen n i * starAdjGen n j) ^ 3 = 1 := by
  have hjpos : 0 < (j : ℕ) := by omega
  have hj1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · rw [starAdjGen_zero hi, starAdjGen_pos hjpos, hj1, ← mul_assoc, ← mul_assoc,
      starGen_mul_self, one_mul]
    exact starGen_mul_pow_three (Fin.ne_of_val_ne (by omega))
  · let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hki : k ≠ i := Fin.ne_of_val_ne (by dsimp [k]; omega)
    have hkj : k ≠ j := Fin.ne_of_val_ne (by dsimp [k]; omega)
    rw [starAdjGen_pos hi, starAdjGen_pos hjpos, hj1]
    change (starGen k * starGen i * starGen k * (starGen i * starGen j * starGen i)) ^ 3 = 1
    rw [starGen_braid hki]
    have hconj : (starGen i * starGen k * starGen i) * (starGen i * starGen j * starGen i) =
        starGen i * (starGen k * starGen j) * starGen i := by
      simp only [mul_assoc]; rw [← mul_assoc (starGen i) (starGen i), starGen_mul_self, one_mul]
    rw [hconj, conj_pow_of_invol (starGen_mul_self n i), starGen_mul_pow_three hkj, mul_one,
      starGen_mul_self]

private theorem starAdjGen_disjoint_comm {n : ℕ} {i j : Fin n} (h : (i : ℕ) + 2 ≤ j) :
    starAdjGen n i * starAdjGen n j = starAdjGen n j * starAdjGen n i := by
  have hjpos : 0 < (j : ℕ) := by omega
  let jm : Fin n := ⟨(j : ℕ) - 1, by omega⟩
  have hijm : i ≠ jm := Fin.ne_of_val_ne (by dsimp [jm]; omega)
  have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
  have hjmj : jm ≠ j := Fin.ne_of_val_ne (by dsimp [jm]; omega)
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · rw [starAdjGen_zero hi, starAdjGen_pos hjpos]
    exact (starGen_comm_rel hjmj hij.symm hijm.symm).symm
  · let im : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have himi : im ≠ i := Fin.ne_of_val_ne (by dsimp [im]; omega)
    have hijm' : im ≠ jm := Fin.ne_of_val_ne (by dsimp [im, jm]; omega)
    have hij' : im ≠ j := Fin.ne_of_val_ne (by dsimp [im]; omega)
    rw [starAdjGen_pos hi, starAdjGen_pos hjpos]
    exact ((Commute.mul_right (starGen_comm_rel himi hijm hijm')
      (starGen_comm_rel himi hij hij')).mul_right (starGen_comm_rel himi hijm hijm')).eq

private theorem starAdjGen_isLiftable (n : ℕ) :
    (CoxeterMatrix.A n).IsLiftable (starAdjGen n) := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simp [starAdjGen_mul_self]
  · by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [TauCeti.coxeterMatrixA_eq_three hadj]
      rcases hadj with h | h
      · exact starAdjGen_adj_pow_three h
      · have hinv : starAdjGen n i * starAdjGen n j = (starAdjGen n j * starAdjGen n i)⁻¹ := by
          rw [mul_inv_rev, starAdjGen_inv, starAdjGen_inv]
        rw [hinv, inv_pow, starAdjGen_adj_pow_three h, inv_one]
    · have hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
        have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h); omega
      rw [TauCeti.coxeterMatrixA_eq_two hfar]
      rcases hfar with h | h
      · exact mul_pow_two_of_commute_involutions (starAdjGen_mul_self n i)
          (starAdjGen_mul_self n j) (starAdjGen_disjoint_comm h)
      · exact mul_pow_two_of_commute_involutions (starAdjGen_mul_self n i)
          (starAdjGen_mul_self n j) (starAdjGen_disjoint_comm h).symm

/-- Inverse homomorphism `Equiv.Perm (Fin (n + 1)) →* PresentedGroup (starPresentationRelators n)`
via `symmCoxeterSystemA n`. -/
noncomputable def permToStarPresentation (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) →* PresentedGroup (starPresentationRelators n) :=
  (symmCoxeterSystemA n).lift ⟨starAdjGen n, starAdjGen_isLiftable n⟩

private theorem permToStarPresentation_transposition (n : ℕ) (j : Fin n) :
    permToStarPresentation n (TauCeti.BraidGroup.transposition (n := n + 1) j) =
      starAdjGen n j := by
  rw [← symmCoxeterSystemA_simple n j]
  exact CoxeterSystem.lift_apply_simple _ (starAdjGen_isLiftable n) j

private theorem starSwap_succ_eq_conj (n m : ℕ) (hm : m + 1 < n) :
    starSwap n ⟨m + 1, hm⟩ = starSwap n ⟨m, by omega⟩ *
        TauCeti.BraidGroup.transposition (n := n + 1) ⟨m + 1, hm⟩ * starSwap n ⟨m, by omega⟩ := by
  rw [starSwap_def, starSwap_def, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
  have hcm : (⟨m + 1, hm⟩ : Fin n).castSucc = (⟨m, by omega⟩ : Fin n).succ := Fin.ext rfl
  rw [hcm]
  exact (swap_mul_swap_mul_swap (Fin.succ_ne_zero _).symm
    (fun h ↦ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.succ_inj.mp h))
    (Fin.succ_ne_zero _).symm).symm

private theorem permToStarPresentation_starSwap (n : ℕ) (j : Fin n) :
    permToStarPresentation n (starSwap n j) = PresentedGroup.of j := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : starSwap n ⟨0, hm⟩ = TauCeti.BraidGroup.transposition (n := n + 1) ⟨0, hm⟩ := by
      rw [starSwap_def, TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; congr 1
    rw [h0, permToStarPresentation_transposition, starAdjGen_zero rfl]
  | succ m ih =>
    have hm' : m < n := by omega
    rw [starSwap_succ_eq_conj n m hm, map_mul, map_mul, ih hm',
      permToStarPresentation_transposition, starAdjGen_pos (by simp)]
    have hsub : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hm'⟩ := Fin.ext (by simp)
    rw [hsub]
    change (starGen ⟨m, hm'⟩ * (starGen ⟨m, hm'⟩ * starGen ⟨m + 1, hm⟩ * starGen ⟨m, hm'⟩) *
      starGen ⟨m, hm'⟩) = starGen ⟨m + 1, hm⟩
    rw [← mul_assoc (starGen ⟨m, hm'⟩), ← mul_assoc (starGen ⟨m, hm'⟩), starGen_mul_self,
      one_mul, mul_assoc, starGen_mul_self, mul_one]

/-- The repaired star-transposition presentation isomorphism
`PresentedGroup (starPresentationRelators n) ≃* Equiv.Perm (Fin (n + 1))` for every `n : ℕ`,
sending `PresentedGroup.of j` to `starSwap n j`. -/
noncomputable def presentedStarPresentationEquiv (n : ℕ) :
    PresentedGroup (starPresentationRelators n) ≃* Equiv.Perm (Fin (n + 1)) :=
  { toFun := starPresentationToPerm n
    invFun := permToStarPresentation n
    map_mul' := (starPresentationToPerm n).map_mul'
    left_inv := fun x ↦ by
      have hcomp :
          (permToStarPresentation n).comp (starPresentationToPerm n) = MonoidHom.id _ :=
        PresentedGroup.ext fun j ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, starPresentationToPerm_of,
            permToStarPresentation_starSwap]
      exact DFunLike.congr_fun hcomp x
    right_inv := fun σ ↦ by
      have hcomp :
          (starPresentationToPerm n).comp (permToStarPresentation n) = MonoidHom.id _ := by
        refine (symmCoxeterSystemA n).ext_simple fun j ↦ ?_
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, symmCoxeterSystemA_simple,
          permToStarPresentation_transposition]
        rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
        · rw [starAdjGen_zero hj, starPresentationToPerm_of, starSwap_def,
            TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
          have hj0 : j.castSucc = (0 : Fin (n + 1)) := Fin.ext hj
          rw [hj0]
        · let jm : Fin n := ⟨(j : ℕ) - 1, by omega⟩
          have hij : jm ≠ j := Fin.ne_of_val_ne (by dsimp [jm]; omega)
          rw [starAdjGen_pos hj, map_mul, map_mul, starPresentationToPerm_of,
            starPresentationToPerm_of, starSwap_braid hij,
            TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
          have hjm : jm.succ = j.castSucc := Fin.ext (by dsimp [jm]; omega)
          rw [hjm]
      exact DFunLike.congr_fun hcomp σ }

/-- `presentedStarPresentationEquiv` maps `PresentedGroup.of j` to `starSwap n j`. -/
@[simp] theorem presentedStarPresentationEquiv_of (n : ℕ) (j : Fin n) :
    presentedStarPresentationEquiv n (PresentedGroup.of j) = starSwap n j :=
  starPresentationToPerm_of n j

/-- Inverse of `presentedStarPresentationEquiv` maps `starSwap n j` to `PresentedGroup.of j`. -/
@[simp] theorem presentedStarPresentationEquiv_symm_starSwap (n : ℕ) (j : Fin n) :
    (presentedStarPresentationEquiv n).symm (starSwap n j) = PresentedGroup.of j :=
  permToStarPresentation_starSwap n j

end Papers.arxiv_2509_17838
