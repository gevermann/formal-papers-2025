module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.BerezinIntegral
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation

/-!
# Grassmann Berezin Determinant and Transverse Quadratic Pfaffian Identity

This module formalizes the Grassmann Berezin integration convention, the determinant formula
`fermiDetBerezin_eq_det`, and the Pfaffian representation of the transverse quadratic partition
function `transQuadPartition` from `arXiv:2510.20398v1` (Section 5.4 and Appendix A.1),
together with formal verification of the sign-factor discrepancy (Erratum 1).

## Main declarations

* `Papers.arxiv_2510_20398.grassmannExp`, `Papers.arxiv_2510_20398.grassmannExp_add`,
  `Papers.arxiv_2510_20398.fermiDetBerezin`, `Papers.arxiv_2510_20398.fermiDetBerezin_eq_det`.
* `Papers.arxiv_2510_20398.pfaffianSourceMat`,
  `Papers.arxiv_2510_20398.isAlternating_pfaffianSourceMat`,
  `Papers.arxiv_2510_20398.transQuadPartition`,
  `Papers.arxiv_2510_20398.transQuadPartitionRing`,
  `Papers.arxiv_2510_20398.transQuadPartition_eq_sign_mul_pfaffian_pow`,
  `Papers.arxiv_2510_20398.transQuadPartitionRing_eq_sign_mul_pfaffian_pow`,
  `Papers.arxiv_2510_20398.transQuadPartition_free_eq_one`,
  `Papers.arxiv_2510_20398.erratum1_pfaffian_sign_counterexample`.

## Source correspondence

* `arXiv:2510.20398v1`, Appendix A.1 (`eq:fermi-measure-convention`, `main.tex:2147-2150`).
* `arXiv:2510.20398v1`, Section 5.4 (`sec:four-fermi`, `main.tex:937-974`).

## Formalization Notes

* Erratum 1 (`main.tex:972`): `Z_{⊥, 2} = (-1)^(m * p * (p + 1) / 2) * (Pf K)^m`; at `p = 5`,
  `N = 6` (`m = 1`), `(Pf K)^1 = -1 ≠ 1 = Z_{⊥, 2}(0, 0, I_5)`.
-/

public section

namespace Papers.arxiv_2510_20398

section GrassmannAndBerezin

noncomputable section

/-! ### 1. Grassmann Exponential and Berezin Determinant Identity -/

/-- Even positive-degree submodule `⨁_{d ≥ 1} ⋀[R]^(2d) M` of `ExteriorAlgebra R M`. -/
def evenPosSubmodule (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R (ExteriorAlgebra R M) :=
  ⨆ d : ℕ, ⋀[R]^(2 * (d + 1)) M

/-- Definitional unfolding of `evenPosSubmodule`. -/
theorem evenPosSubmodule_def (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    evenPosSubmodule R M = ⨆ d : ℕ, ⋀[R]^(2 * (d + 1)) M := by rfl

private lemma ι_mem_ext1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    ExteriorAlgebra.ι R m ∈ ⋀[R]^1 M := by
  rw [ExteriorAlgebra.exteriorPower, pow_one]; exact LinearMap.mem_range_self _ m

/-- Every product of two degree-`1` generators lies in `evenPosSubmodule R M`. -/
theorem ι_mul_ι_mem_evenPos {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v ∈ evenPosSubmodule R M :=
  Submodule.mem_iSup_of_mem 0
    (by simpa using SetLike.mul_mem_graded (ι_mem_ext1 (R := R) u) (ι_mem_ext1 (R := R) v))

/-- Elements of `evenPosSubmodule R M` are central in `ExteriorAlgebra R M`. -/
theorem commute_evenPos {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ω : ExteriorAlgebra R M} (hω : ω ∈ evenPosSubmodule R M) (a : ExteriorAlgebra R M) :
    Commute ω a :=
  Submodule.iSup_induction _ (motive := fun z ↦ Commute z a) (evenPosSubmodule_def R M ▸ hω)
    (fun _ _ hx ↦ ExteriorAlgebra.commute_of_mem_exteriorPower_even (even_two_mul _) hx a)
    (Commute.zero_left a) (fun _ _ hx hy ↦ hx.add_left hy)

private def extFiltGe (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    Submodule R (ExteriorAlgebra R M) := ⨆ d : ℕ, ⋀[R]^(k + d) M

private lemma evenPos_le_extFiltGe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    evenPosSubmodule R M ≤ extFiltGe R M 2 :=
  iSup_le fun d ↦ by
    rw [show 2 * (d + 1) = 2 + 2 * d by omega]
    exact le_iSup (fun t : ℕ ↦ ⋀[R]^(2 + t) M) (2 * d)

private lemma mul_mem_extFiltGe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ extFiltGe R M a) (hy : y ∈ extFiltGe R M b) :
    x * y ∈ extFiltGe R M (a + b) :=
  Submodule.iSup_induction _ (motive := fun x' ↦ x' * y ∈ extFiltGe R M (a + b)) hx
    (fun d₁ _ hu ↦ Submodule.iSup_induction _ (motive := fun y' ↦ _ * y' ∈ extFiltGe R M (a + b))
      hy (fun d₂ _ hv ↦ Submodule.mem_iSup_of_mem (d₁ + d₂) (by
        rw [← show (a + d₁) + (b + d₂) = a + b + (d₁ + d₂) by omega]
        exact SetLike.mul_mem_graded hu hv))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)

private lemma pow_mem_extFiltGe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ extFiltGe R M k) :
    ∀ m : ℕ, x ^ m ∈ extFiltGe R M (m * k)
  | 0 => by rw [pow_zero, zero_mul]; exact Submodule.mem_iSup_of_mem 0 (by simp)
  | m + 1 => by rw [pow_succ, Nat.succ_mul]; exact mul_mem_extFiltGe (pow_mem_extFiltGe hx m) hx

private lemma extFiltGe_eq_bot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {k : ℕ} (hk : Module.finrank R M < k) :
    extFiltGe R M k = ⊥ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (ExteriorAlgebra R M) := Module.subsingleton R _
    exact Subsingleton.elim _ _
  · classical
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    cases nonempty_fintype (Module.Free.ChooseBasisIndex R M)
    let _ : LinearOrder (Module.Free.ChooseBasisIndex R M) :=
      WellOrderingRel.isWellOrder.linearOrder
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex R M) = Module.finrank R M :=
      (Module.finrank_eq_card_basis b).symm
    rw [extFiltGe, iSup_eq_bot]; intro t
    have : IsEmpty (Set.powersetCard (Module.Free.ChooseBasisIndex R M) (k + t)) :=
      ⟨fun ⟨s, hs⟩ ↦ by have := Finset.card_le_univ s; have : s.card = k + t := hs; omega⟩
    have htop : (⊤ : Submodule R (⋀[R]^(k + t) M)) = ⊥ := by
      rw [← (b.exteriorPower (k + t)).span_eq, Set.range_eq_empty, Submodule.span_empty]
    rw [eq_bot_iff]; intro x hx
    have hsub : (⟨x, hx⟩ : ⋀[R]^(k + t) M) ∈ (⊤ : Submodule R _) := trivial
    rw [htop, Submodule.mem_bot] at hsub; exact congrArg Subtype.val hsub

private lemma pow_even_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {ω : ExteriorAlgebra R M}
    (hω : ω ∈ evenPosSubmodule R M) {d : ℕ} (hd : Module.finrank R M < d * 2) : ω ^ d = 0 := by
  have h := pow_mem_extFiltGe (evenPos_le_extFiltGe hω) d
  rwa [extFiltGe_eq_bot hd, Submodule.mem_bot] at h

/-- Terminating Grassmann exponential `∑_{k=0}^n (k!)⁻¹ ω^k` on `ExteriorAlgebra R M`. -/
def grassmannExp {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    (n : ℕ) (ω : ExteriorAlgebra R M) : ExteriorAlgebra R M :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ • ω ^ k

/-- Defining formula for `grassmannExp`. -/
theorem grassmannExp_def {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    (n : ℕ) (ω : ExteriorAlgebra R M) :
    grassmannExp n ω =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (k.factorial : ℚ)⁻¹ • ω ^ k := by rfl

/-- At `ω = 0`, `grassmannExp n 0 = 1`. -/
@[simp]
theorem grassmannExp_zero {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    (n : ℕ) : grassmannExp n (0 : ExteriorAlgebra R M) = 1 := by
  rw [grassmannExp_def, Finset.sum_eq_single 0] <;> simp_all [zero_pow]

/-- Functoriality of `grassmannExp` under `ExteriorAlgebra.map f`. -/
@[simp]
theorem grassmannExp_map {R M N : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (n : ℕ) (ω : ExteriorAlgebra R M) :
    ExteriorAlgebra.map f (grassmannExp n ω) = grassmannExp n (ExteriorAlgebra.map f ω) := by
  simp [grassmannExp_def, map_sum, map_smul, map_pow]

private lemma sum_range_sub_eq {A : Type*} [AddCommMonoid A] (g : ℕ → ℕ → A) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), g i j) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), g i (k - i)
  | 0 => by simp
  | n + 1 => by
    have hstep : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 + 1 - i), g i j) =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), g i j) +
          ∑ i ∈ Finset.range (n + 1), g i (n + 1 - i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 + 1 - i = (n + 1 - i) + 1 by omega, Finset.sum_range_succ]
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1),
      show n + 1 + 1 - (n + 1) = 1 by omega, Finset.sum_range_one, hstep, sum_range_sub_eq g n,
      add_assoc, Finset.sum_range_succ (n := n + 1), Nat.sub_self]

/-- Multiplicativity `grassmannExp n (ω₁ + ω₂) = grassmannExp n ω₁ * grassmannExp n ω₂` for any
commuting elements whose mixed powers of total degree `> n` vanish. -/
theorem grassmannExp_add_of_mul_pow_eq_zero {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {n : ℕ} {ω₁ ω₂ : ExteriorAlgebra R M}
    (hcomm : Commute ω₁ ω₂) (hvan : ∀ i j : ℕ, n < i + j → ω₁ ^ i * ω₂ ^ j = 0) :
    grassmannExp n (ω₁ + ω₂) = grassmannExp n ω₁ * grassmannExp n ω₂ := by
  let f : ℕ → ExteriorAlgebra R M := fun i ↦ algebraMap ℚ R (i.factorial : ℚ)⁻¹ • ω₁ ^ i
  let g : ℕ → ExteriorAlgebra R M := fun j ↦ algebraMap ℚ R (j.factorial : ℚ)⁻¹ • ω₂ ^ j
  rw [grassmannExp_def, grassmannExp_def, grassmannExp_def]
  simp_rw [hcomm.add_pow, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum]
  have hrhs : (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i * g j) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
    rw [← sum_range_sub_eq (fun i j ↦ f i * g j) n]
    refine Finset.sum_congr rfl fun i hi ↦
      (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_).symm
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : n + 1 - i ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    dsimp [f, g]; rw [smul_mul_smul_comm, hvan i j (by omega), smul_zero]
  change _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i * g j
  rw [hrhs]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hik := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hnat : (k.choose i : ExteriorAlgebra R M) =
      algebraMap ℚ R (k.choose i : ℚ) • (1 : ExteriorAlgebra R M) := by simp [Algebra.smul_def]
  dsimp [f, g]; rw [hnat, mul_smul_comm, mul_one, smul_smul, smul_mul_smul_comm]; congr 1
  have hc : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hq : (k.factorial : ℚ)⁻¹ * (k.choose i : ℚ) =
      (i.factorial : ℚ)⁻¹ * ((k - i).factorial : ℚ)⁻¹ := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; linarith
  rw [← map_mul, hq, map_mul]

/-- Exponential addition law `grassmannExp n (ω₁ + ω₂) = grassmannExp n ω₁ * grassmannExp n ω₂`
for even positive-degree elements when `Module.finrank R M ≤ 2 * n`. -/
theorem grassmannExp_add {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {n : ℕ} (hn : Module.finrank R M ≤ 2 * n)
    {ω₁ ω₂ : ExteriorAlgebra R M} (h₁ : ω₁ ∈ evenPosSubmodule R M)
    (h₂ : ω₂ ∈ evenPosSubmodule R M) :
    grassmannExp n (ω₁ + ω₂) = grassmannExp n ω₁ * grassmannExp n ω₂ := by
  refine grassmannExp_add_of_mul_pow_eq_zero (commute_evenPos h₁ ω₂) fun i j h ↦ ?_
  have hmul : ω₁ ^ i * ω₂ ^ j ∈ extFiltGe R M (i * 2 + j * 2) :=
    mul_mem_extFiltGe (pow_mem_extFiltGe (evenPos_le_extFiltGe h₁) i)
      (pow_mem_extFiltGe (evenPos_le_extFiltGe h₂) j)
  rwa [extFiltGe_eq_bot (by omega), Submodule.mem_bot] at hmul

/-- Finite ordered product law for `grassmannExp` on even positive-degree `Fin k` families. -/
theorem grassmannExp_sum_fin {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {k n : ℕ} (hn : Module.finrank R M ≤ 2 * n)
    (f : Fin k → ExteriorAlgebra R M) (hf : ∀ i : Fin k, f i ∈ evenPosSubmodule R M) :
    grassmannExp n (∑ i : Fin k, f i) =
      (List.ofFn fun i : Fin k ↦ grassmannExp n (f i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, grassmannExp_add hn (hf 0) (Submodule.sum_mem _ fun i _ ↦ hf i.succ),
      List.ofFn_succ, List.prod_cons, ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

/-- Grassmann Berezin integral of `exp(ψ̄ M ψ)` over `2 * n` Grassmann generators, where even
indices `2 * i` represent `ψ̄_i` and odd indices `2 * i + 1` represent `ψ_i`. -/
def fermiDetBerezin {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : R :=
  (Pi.basisFun R (Fin (2 * n))).topIntegral
    (grassmannExp n
      (∑ i : Fin n, ∑ j : Fin n,
        M i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ (1 : R)) *
          ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : R)))))

/-- Definitional unfolding of `fermiDetBerezin`. -/
theorem fermiDetBerezin_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    fermiDetBerezin n M =
      (Pi.basisFun R (Fin (2 * n))).topIntegral
        (grassmannExp n
          (∑ i : Fin n, ∑ j : Fin n,
            M i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ (1 : R)) *
              ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : R))))) := by rfl

private lemma grassmannExp_one_plus_sq_zero {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {n : ℕ} (hn : 1 ≤ n) {ω : ExteriorAlgebra R M}
    (hsq : ω * ω = 0) : grassmannExp n ω = 1 + ω := by
  rw [grassmannExp_def, ← Finset.sum_subset (s₁ := ({0, 1} : Finset ℕ)) (fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk <;> simp_all [Finset.mem_range]; omega)]
  · simp
  · intro k _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    rw [pow_add, pow_two, hsq, mul_zero, smul_zero]

private lemma list_ofFn_prod_pair {A : Type*} [Monoid A] :
    ∀ (n : ℕ) (f : Fin (2 * n) → A), (List.ofFn f).prod =
      (List.ofFn fun i : Fin n ↦ f ⟨2 * i.1, by omega⟩ * f ⟨2 * i.1 + 1, by omega⟩).prod
  | 0, _ => by simp
  | n + 1, f => by
    have hL : List.ofFn f = f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
        List.ofFn (fun k : Fin (2 * n) ↦ f ⟨k.1 + 2, by omega⟩) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      exact congrArg₂ List.cons rfl (congrArg₂ List.cons (congrArg f (Fin.ext rfl))
        (congrArg List.ofFn (funext fun k : Fin (2 * n) ↦ congrArg f (Fin.ext (by simp)))))
    rw [hL, List.prod_cons, List.prod_cons, ← mul_assoc,
      list_ofFn_prod_pair n fun k : Fin (2 * n) ↦ f ⟨k.1 + 2, by omega⟩,
      List.ofFn_succ, List.prod_cons]; congr 1

/-- Top exterior basis element `b.ExteriorAlgebra Finset.univ` equals `∏_i ι(b i)`. -/
theorem basis_univ_eq_prod_ofFn {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (b : Module.Basis (Fin m) R M) :
    b.ExteriorAlgebra Finset.univ = (List.ofFn fun i : Fin m ↦ ExteriorAlgebra.ι R (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_fin m), ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply]
  have heq : (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_fin m)) : Fin m → Fin m) = id :=
    (Finset.orderEmbOfFin_unique (Finset.card_fin m) (fun _ ↦ Finset.mem_univ _)
      strictMono_id).symm
  congr 1; exact congrArg List.ofFn (funext fun i ↦ congrArg (fun j ↦ ExteriorAlgebra.ι R (b j))
    (congrFun heq i))

/-- Ordered product of standard interleaved pairs `(ψ̄_i, ψ_i)` equals the top basis element. -/
theorem prod_univ_pair_ι_eq_basis_univ {R : Type*} [CommRing R] (n : ℕ) :
    (List.ofFn fun i : Fin n ↦ ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ (1 : R)) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1 + 1, by omega⟩ (1 : R))).prod =
      (Pi.basisFun R (Fin (2 * n))).ExteriorAlgebra Finset.univ := by
  rw [basis_univ_eq_prod_ofFn]
  simp_rw [fun k : Fin (2 * n) ↦ (Pi.basisFun_apply R (Fin (2 * n)) k).symm]
  exact (list_ofFn_prod_pair n (fun k ↦ ExteriorAlgebra.ι R (Pi.basisFun R (Fin (2 * n)) k))).symm

private def extFiltLe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    Submodule R (ExteriorAlgebra R M) := ⨆ d : Fin (k + 1), ⋀[R]^(d : ℕ) M

private lemma extFiltLe_mono {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : ℕ} (hab : a ≤ b) : (extFiltLe (R := R) (M := M) a) ≤ extFiltLe b :=
  iSup_le fun d ↦ le_iSup (fun t : Fin (b + 1) ↦ ⋀[R]^(t : ℕ) M) ⟨d.1, by omega⟩

private lemma mul_mem_extFiltLe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ extFiltLe a) (hy : y ∈ extFiltLe b) :
    x * y ∈ extFiltLe (a + b) :=
  Submodule.iSup_induction _ (motive := fun x' ↦ x' * y ∈ extFiltLe (a + b)) hx
    (fun d₁ _ hu ↦ Submodule.iSup_induction _ (motive := fun y' ↦ _ * y' ∈ extFiltLe (a + b))
      hy (fun d₂ _ hv ↦ Submodule.mem_iSup_of_mem ⟨d₁.1 + d₂.1, by omega⟩
        (SetLike.mul_mem_graded hu hv))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂))
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)

private lemma prod_one_add_sub_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ l : List (ExteriorAlgebra R M), (∀ a ∈ l, a ∈ ⋀[R]^2 M) →
      l.prod ∈ ⋀[R]^(2 * l.length) M ∧ (l.map (1 + ·)).prod - l.prod ∈ extFiltLe (2 * l.length - 1)
  | [], _ => ⟨by simp, by simp⟩
  | a :: t, h => by
    have ha : a ∈ ⋀[R]^2 M := h a List.mem_cons_self
    obtain ⟨htP, htsub⟩ := prod_one_add_sub_mem t fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, List.length_cons, mul_add, mul_one, add_comm (2 * t.length)]
      exact SetLike.mul_mem_graded ha htP
    · cases t with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          add_sub_cancel_right, List.length_cons, List.length_nil]
        exact Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (by simp)
      | cons b s =>
        have hP : ((b :: s).map (1 + ·)).prod ∈ extFiltLe (2 * (b :: s).length) := by
          rw [← sub_add_cancel ((b :: s).map (1 + ·)).prod (b :: s).prod]
          exact Submodule.add_mem _ (extFiltLe_mono (by dsimp; omega) htsub)
            (Submodule.mem_iSup_of_mem ⟨2 * (b :: s).length, by omega⟩ htP)
        rw [List.map_cons, List.prod_cons, List.prod_cons, one_add_mul,
          show (((b :: s).map (1 + ·)).prod + a * ((b :: s).map (1 + ·)).prod) - a * (b :: s).prod =
            ((b :: s).map (1 + ·)).prod + a * (((b :: s).map (1 + ·)).prod - (b :: s).prod) by
            rw [mul_sub]; abel]
        exact Submodule.add_mem _ (extFiltLe_mono (by dsimp; omega) hP)
          (extFiltLe_mono (by dsimp; omega)
            (mul_mem_extFiltLe (Submodule.mem_iSup_of_mem (⟨2, by omega⟩ : Fin 3) ha) htsub))

private def interleaveEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun k := if hk : k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩ else Sum.inr ⟨k.1 / 2, by omega⟩
  left_inv x := by rcases x with i | j <;> simp [Fin.ext_iff]; omega
  right_inv k := by by_cases hk : k.1 % 2 = 0 <;> simp [hk, Fin.ext_iff] <;> omega

@[simp] private lemma interleaveEquiv_inl {p : ℕ} (i : Fin p) :
    interleaveEquiv p (Sum.inl i) = ⟨2 * i.1, by omega⟩ := rfl

@[simp] private lemma interleaveEquiv_inr {p : ℕ} (j : Fin p) :
    interleaveEquiv p (Sum.inr j) = ⟨2 * j.1 + 1, by omega⟩ := rfl

/-- **Berezin determinant identity (`eq:fermi-measure-convention`, `main.tex:2149`)**:
`∫ Dψ̄ Dψ exp(ψ̄ M ψ) = det M`. -/
theorem fermiDetBerezin_eq_det {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : fermiDetBerezin n M = M.det := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  cases n with
  | zero =>
    have h1 := prod_univ_pair_ι_eq_basis_univ (R := R) 0
    simp only [List.ofFn_zero, List.prod_nil] at h1
    rw [fermiDetBerezin_def]; simp only [Finset.univ_eq_empty, Finset.sum_empty, grassmannExp_zero,
      Matrix.det_fin_zero]; rw [h1, (Pi.basisFun R (Fin (2 * 0))).topIntegral_basis_univ]
  | succ n =>
    let b := Pi.basisFun R (Fin (2 * (n + 1)))
    let b' := b.reindex (interleaveEquiv (n + 1)).symm
    let T : Module.End R (Fin (2 * (n + 1)) → R) :=
      b'.constr R (Sum.elim (fun j ↦ ∑ i : Fin (n + 1), M i j • b' (Sum.inl i))
        (fun j ↦ b' (Sum.inr j)))
    have hb'_inl (j : Fin (n + 1)) : b' (Sum.inl j) = Pi.single ⟨2 * j.1, by omega⟩ 1 := by
      simp [b', b]
    have hb'_inr (j : Fin (n + 1)) : b' (Sum.inr j) = Pi.single ⟨2 * j.1 + 1, by omega⟩ 1 := by
      simp [b', b]
    have hT_even (j : Fin (n + 1)) :
        T (b' (Sum.inl j)) = ∑ i : Fin (n + 1), M i j • b' (Sum.inl i) := by
      dsimp only [T]; rw [Module.Basis.constr_basis]; rfl
    have hT_odd (j : Fin (n + 1)) : T (b' (Sum.inr j)) = b' (Sum.inr j) := by
      dsimp only [T]; rw [Module.Basis.constr_basis]; rfl
    let ω : Fin (n + 1) → ExteriorAlgebra R (Fin (2 * (n + 1)) → R) := fun j ↦
      ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1, by omega⟩ (1 : R)) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : R))
    have hmap : ExteriorAlgebra.map T (∑ j : Fin (n + 1), ω j) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          M i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ (1 : R)) *
            ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ (1 : R))) := by
      have hω_eq (j : Fin (n + 1)) :
          ω j = ExteriorAlgebra.ι R (b' (Sum.inl j)) * ExteriorAlgebra.ι R (b' (Sum.inr j)) := by
        simp [ω, hb'_inl, hb'_inr]
      simp_rw [hω_eq, map_sum, map_mul, ExteriorAlgebra.map_apply_ι, hT_even, hT_odd,
        map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, hb'_inl, hb'_inr]
      exact Finset.sum_comm
    have hdet : LinearMap.det T = M.det := by
      rw [← LinearMap.det_toMatrix b' T]
      have hmat : LinearMap.toMatrix b' b' T = Matrix.fromBlocks M 0 0 1 := by
        ext r c; rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
        rcases c with j | j
        · rw [hT_even, map_sum]; simp_rw [map_smul, smul_eq_mul, Module.Basis.coord_apply,
            b'.repr_self, Finsupp.single_apply]
          rcases r with i | i <;> simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
        · rw [hT_odd, Module.Basis.coord_apply, b'.repr_self]
          rcases r with i | i
          · simp [Matrix.fromBlocks_apply₁₂]
          · simp [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have hω_sq (j : Fin (n + 1)) : ω j * ω j = 0 := by
      let x : ExteriorAlgebra R (Fin (2 * (n + 1)) → R) :=
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1, by omega⟩ 1)
      let y : ExteriorAlgebra R (Fin (2 * (n + 1)) → R) :=
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ 1)
      have hswap : y * x = -(x * y) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      calc (x * y) * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
        _ = -((x * x) * (y * y)) := by rw [hswap]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
    have hexp_sum : grassmannExp (n + 1) (∑ j : Fin (n + 1), ω j) =
        (List.ofFn fun j : Fin (n + 1) ↦ 1 + ω j).prod := by
      rw [grassmannExp_sum_fin (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
        ω (fun _ ↦ ι_mul_ι_mem_evenPos _ _)]
      exact congrArg List.prod (congrArg List.ofFn
        (funext fun j ↦ grassmannExp_one_plus_sq_zero (by omega) (hω_sq j)))
    obtain ⟨_, hsub⟩ := prod_one_add_sub_mem (List.ofFn ω) fun a ha ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      simpa [ω] using SetLike.mul_mem_graded (ι_mem_ext1 _) (ι_mem_ext1 _)
    have hzero :
        b.topIntegral ((List.ofFn ω).map (1 + ·)).prod = b.topIntegral (List.ofFn ω).prod := by
      have hz : b.topIntegral (((List.ofFn ω).map (1 + ·)).prod - (List.ofFn ω).prod) = 0 :=
        Submodule.iSup_induction _ (motive := fun z ↦ b.topIntegral z = 0) hsub
          (fun d _ hy ↦ b.topIntegral_eq_zero_of_mem_exteriorPower_ne hy (by
            have hd : (d : ℕ) < 2 * (n + 1) - 1 + 1 := by simpa [List.length_ofFn] using d.2
            rw [Fintype.card_fin]; omega))
          (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      rwa [map_sub, sub_eq_zero] at hz
    have hlist : (List.ofFn fun j : Fin (n + 1) ↦ 1 + ω j) = (List.ofFn ω).map (1 + ·) := by
      rw [List.map_ofFn]; rfl
    rw [fermiDetBerezin_def, ← hmap, ← grassmannExp_map, b.topIntegral_map, hdet, hexp_sum,
      hlist, hzero, prod_univ_pair_ι_eq_basis_univ (n + 1), b.topIntegral_basis_univ, mul_one]

end

end GrassmannAndBerezin

section PfaffianBerezin

noncomputable section

/-! ### 2. Pfaffian–Berezin Identity and Erratum 1 -/

/-- Alternating `2p × 2p` source matrix `K = [[kBarᵀ - kBar, -kTilde], [kTildeᵀ, kᵀ - k]]`
(`main.tex:963-966`). -/
def pfaffianSourceMat {R : Type*} [CommRing R] (p : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) : Matrix (Fin (2 * p)) (Fin (2 * p)) R :=
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (by omega))
  Matrix.reindex e e
    (Matrix.fromBlocks (kBar.transpose - kBar) (-kTilde) kTilde.transpose (k.transpose - k))

/-- Definitional unfolding of `pfaffianSourceMat`. -/
theorem pfaffianSourceMat_def {R : Type*} [CommRing R] (p : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    pfaffianSourceMat p kBar k kTilde =
      let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (by omega))
      Matrix.reindex e e (Matrix.fromBlocks (kBar.transpose - kBar) (-kTilde)
        kTilde.transpose (k.transpose - k)) := by
  rfl

/-- `pfaffianSourceMat p kBar k kTilde` is alternating over every commutative ring `R`. -/
theorem isAlternating_pfaffianSourceMat {R : Type*} [CommRing R] (p : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    (pfaffianSourceMat p kBar k kTilde).IsAlternating := by
  have hB : (Matrix.fromBlocks (kBar.transpose - kBar) (-kTilde) kTilde.transpose
      (k.transpose - k)).IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, ?_⟩
    · ext r c; rcases r with i | i <;> rcases c with j | j <;> simp [sub_eq_add_neg]
    · rintro (i | i) <;> simp
  exact hB.submatrix _

private lemma copyIdx_lt {p m : ℕ} (a : Fin m) (i : Fin p) : a.1 * p + i.1 < p * m := by
  calc a.1 * p + i.1 < a.1 * p + p := Nat.add_lt_add_left i.2 _
    _ = (a.1 + 1) * p := by ring
    _ ≤ m * p := Nat.mul_le_mul_right p a.2
    _ = p * m := Nat.mul_comm m p

private lemma copyIdx_even_lt {p m : ℕ} (a : Fin m) (i : Fin p) :
    2 * (a.1 * p + i.1) < 2 * p * m := by
  have := copyIdx_lt a i; rw [Nat.mul_assoc]; omega

private lemma copyIdx_odd_lt {p m : ℕ} (a : Fin m) (i : Fin p) :
    2 * (a.1 * p + i.1) + 1 < 2 * p * m := by
  have := copyIdx_lt a i; rw [Nat.mul_assoc]; omega

/-- Transverse-copy quadratic Grassmann action `S_{⊥,2}` (`eq:fourfermi-squad`, `main.tex:939`)
on `ExteriorAlgebra R (Fin (2 * p * m) → R)`. -/
def transQuadAction {R : Type*} [CommRing R] (p m : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) : ExteriorAlgebra R (Fin (2 * p * m) → R) :=
  ∑ i : Fin p, ∑ j : Fin p,
    (kBar i j • (∑ a : Fin m,
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)) +
      k i j • (∑ a : Fin m,
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)) +
      kTilde i j • (∑ a : Fin m,
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
          by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
          by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)))

/-- Definitional unfolding of `transQuadAction`. -/
theorem transQuadAction_def {R : Type*} [CommRing R] (p m : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    transQuadAction p m kBar k kTilde =
      ∑ i : Fin p, ∑ j : Fin p,
        (kBar i j • (∑ a : Fin m,
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
              by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1),
              by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)) +
          k i j • (∑ a : Fin m,
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1) + 1,
              by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
              by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1)) +
          kTilde i j • (∑ a : Fin m,
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + i.1),
              by rw [Nat.mul_assoc]; nlinarith [a.2, i.2]⟩ 1) *
            ExteriorAlgebra.ι R (Pi.single ⟨2 * (a.1 * p + j.1) + 1,
              by rw [Nat.mul_assoc]; nlinarith [a.2, j.2]⟩ 1))) := by
  rfl

/-- Transverse-copy quadratic partition function `Z_{⊥,2}` (`eq:fourfermi-squad`,
`main.tex:939-941`). -/
def transQuadPartition (p m : ℕ) (kBar k kTilde : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (Pi.basisFun ℝ (Fin (2 * p * m))).topIntegral
    (grassmannExp (p * m) (transQuadAction p m kBar k kTilde))

/-- Definitional unfolding of `transQuadPartition`. -/
theorem transQuadPartition_def (p m : ℕ) (kBar k kTilde : Matrix (Fin p) (Fin p) ℝ) :
    transQuadPartition p m kBar k kTilde =
      (Pi.basisFun ℝ (Fin (2 * p * m))).topIntegral
        (grassmannExp (p * m) (transQuadAction p m kBar k kTilde)) := by rfl

private lemma ιMulti_cast_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} (h : m = n) (u : Fin m → M) (v : Fin n → M)
    (huv : ∀ i : Fin m, u i = v (Fin.cast h i)) :
    ExteriorAlgebra.ιMulti R m u = ExteriorAlgebra.ιMulti R n v := by
  subst h; congr 1; exact funext huv

private lemma map_basis_mem_exteriorPower {R M N κ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [LinearOrder κ]
    (b : Module.Basis κ R M) (f : M →ₗ[R] N) (S : Finset κ) :
    ExteriorAlgebra.map f (b.ExteriorAlgebra S) ∈ ⋀[R]^S.card N := by
  rw [ExteriorAlgebra.basis_apply_ofCard b rfl, ExteriorAlgebra.map_apply_ιMulti]
  exact ExteriorAlgebra.ιMulti_range R S.card ⟨_, rfl⟩

private lemma topIntegral_finCongr {R : Type*} [CommRing R] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (z : ExteriorAlgebra R (Fin n₁ → R)) :
    let cIso : (Fin n₁ → R) ≃ₗ[R] (Fin n₂ → R) := LinearEquiv.funCongrLeft R R (finCongr h.symm)
    (Pi.basisFun R (Fin n₂)).topIntegral (ExteriorAlgebra.map cIso.toLinearMap z) =
      (Pi.basisFun R (Fin n₁)).topIntegral z := by
  subst h; intro cIso; have hId : cIso.toLinearMap = LinearMap.id := by ext f i; rfl
  simp [hId]

private lemma ι_mul_ιMulti_succAbove {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ (m : ℕ) (k : Fin (m + 1)) (v : Fin (m + 1) → M),
      ExteriorAlgebra.ι R (v k) * ExteriorAlgebra.ιMulti R m (v ∘ k.succAbove) =
        ((-1 : ℤˣ) ^ k.1) • ExteriorAlgebra.ιMulti R (m + 1) v
  | 0, k, v => by
    rw [Fin.eq_zero k, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]; simp
  | m + 1, k, v => by
    refine Fin.cases (by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Fin.succAbove_zero,
        ExteriorAlgebra.ιMulti_succ_apply]; rfl) (fun j ↦ ?_) k
    have hcomp : ExteriorAlgebra.ιMulti R (m + 1) (v ∘ j.succ.succAbove) =
        ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R m ((v ∘ Fin.succ) ∘ j.succAbove) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]; congr 2; ext x; simp [Matrix.vecTail]
    have hswap : ExteriorAlgebra.ι R (v j.succ) * ExteriorAlgebra.ι R (v 0) =
        -(ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ι R (v j.succ)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) (v j.succ) (v 0))
    have ih := ι_mul_ιMulti_succAbove (R := R) m j (v ∘ Fin.succ)
    dsimp only [Function.comp_apply] at ih
    calc ExteriorAlgebra.ι R (v j.succ) * ExteriorAlgebra.ιMulti R (m + 1) (v ∘ j.succ.succAbove)
        = -(ExteriorAlgebra.ι R (v 0) * (ExteriorAlgebra.ι R (v j.succ) *
            ExteriorAlgebra.ιMulti R m ((v ∘ Fin.succ) ∘ j.succAbove))) := by
          rw [hcomp, ← mul_assoc, hswap, neg_mul, mul_assoc]
      _ = ((-1 : ℤˣ) ^ j.succ.1) • ExteriorAlgebra.ιMulti R (m + 1 + 1) v := by
          rw [ih, mul_smul_comm, ExteriorAlgebra.ιMulti_succ_apply, Units.smul_def, Units.smul_def,
            ← neg_zsmul]; simp [pow_succ]; rfl

private lemma topIntegral_insert_pair {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) (b : Module.Basis (Fin (2 * (n + 1))) R M) (k : Fin (2 * n + 1))
    (z : ExteriorAlgebra R (Fin (2 * n) → R)) :
    let succCast : Fin (2 * n + 1) → Fin (2 * (n + 1)) := fun i ↦ Fin.cast (by omega) i.succ
    let incl : (Fin (2 * n) → R) →ₗ[R] M :=
      (Pi.basisFun R (Fin (2 * n))).constr R fun j ↦ b (succCast (k.succAbove j))
    b.topIntegral (ExteriorAlgebra.ι R (b 0) * ExteriorAlgebra.ι R (b (succCast k)) *
        ExteriorAlgebra.map incl z) =
      (-1 : R) ^ k.1 * (Pi.basisFun R (Fin (2 * n))).topIntegral z := by
  intro succCast incl; let b₂ := Pi.basisFun R (Fin (2 * n))
  let L : ExteriorAlgebra R (Fin (2 * n) → R) →ₗ[R] R :=
    b.topIntegral.comp ((LinearMap.mulLeft R
      (ExteriorAlgebra.ι R (b 0) * ExteriorAlgebra.ι R (b (succCast k)))).comp
      (ExteriorAlgebra.map incl).toLinearMap)
  change L z = ((-1 : R) ^ k.1 • b₂.topIntegral) z
  refine LinearMap.congr_fun (b₂.ExteriorAlgebra.ext fun S ↦ ?_) z
  change b.topIntegral (ExteriorAlgebra.ι R (b 0) * ExteriorAlgebra.ι R (b (succCast k)) *
      ExteriorAlgebra.map incl (b₂.ExteriorAlgebra S)) =
    (-1 : R) ^ k.1 * b₂.topIntegral (b₂.ExteriorAlgebra S)
  by_cases hS : S = Finset.univ
  · subst hS
    rw [b₂.topIntegral_basis_univ, mul_one, basis_univ_eq_prod_ofFn b₂, map_list_prod,
      List.map_ofFn]
    have hprod : (List.ofFn (⇑(ExteriorAlgebra.map incl) ∘ fun j : Fin (2 * n) ↦
          ExteriorAlgebra.ι R (b₂ j))).prod =
        ExteriorAlgebra.ιMulti R (2 * n) ((b ∘ succCast) ∘ k.succAbove) := by
      rw [ExteriorAlgebra.ιMulti_apply]
      exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ by simp [incl, b₂]))
    have hrest : ExteriorAlgebra.ι R (b 0) * ExteriorAlgebra.ιMulti R (2 * n + 1) (b ∘ succCast) =
        b.ExteriorAlgebra Finset.univ := by
      rw [basis_univ_eq_prod_ofFn b, ← ExteriorAlgebra.ιMulti_apply,
        ιMulti_cast_eq (by omega : 2 * (n + 1) = (2 * n + 1) + 1) b
          (Fin.cons (b 0) (b ∘ succCast)) (fun ⟨j, hj⟩ ↦ by cases j <;> rfl),
        ExteriorAlgebra.ιMulti_succ_apply (v := Fin.cons (b 0) (b ∘ succCast))]; rfl
    rw [hprod, mul_assoc, show b (succCast k) = (b ∘ succCast) k from rfl,
      ι_mul_ιMulti_succAbove (2 * n) k (b ∘ succCast), mul_smul_comm, hrest, Units.smul_def,
      map_zsmul, b.topIntegral_basis_univ, zsmul_eq_mul, mul_one]; simp
  · rw [b₂.topIntegral_basis_of_ne hS, mul_zero]
    have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle
    have hne : S.card ≠ 2 * n := fun heq ↦ hS (Finset.eq_univ_of_card S (by simpa using heq))
    exact b.topIntegral_eq_zero_of_mem_exteriorPower_ne
      (SetLike.mul_mem_graded (SetLike.mul_mem_graded (ι_mem_ext1 _) (ι_mem_ext1 _))
        (map_basis_mem_exteriorPower b₂ incl S)) (by rw [Fintype.card_fin]; omega)

private lemma sum_strictUpper_even {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Type*} [Fintype I] [LinearOrder I] (f : I → I → R) (v : I → M) :
    (∑ r : I, ∑ s : I,
      if r < s then f r s • (ExteriorAlgebra.ι R (v r) * ExteriorAlgebra.ι R (v s)) else 0) ∈
      evenPosSubmodule R M :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ by
    split_ifs
    · exact Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _)
    · exact Submodule.zero_mem _

private lemma topIntegral_grassmannExp_strictUpper_eq_pfaffian.{u} {R M : Type u} [CommRing R]
    [Algebra ℚ R] [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) (b : Module.Basis (Fin (2 * n)) R M)
      {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : A.IsAlternating),
      b.topIntegral (grassmannExp n
        (∑ r : Fin (2 * n), ∑ s : Fin (2 * n),
          if r < s then A r s • (ExteriorAlgebra.ι R (b r) * ExteriorAlgebra.ι R (b s))
          else 0)) = hA.pfaffian
  | 0, b, A, hA => by
    have hz : (∑ r : Fin (2 * 0), ∑ s : Fin (2 * 0),
        if r < s then A r s • (ExteriorAlgebra.ι R (b r) * ExteriorAlgebra.ι R (b s))
        else 0) = 0 := Finset.sum_eq_zero fun r _ ↦ Fin.elim0 r
    have h1 : (1 : ExteriorAlgebra R M) = b.ExteriorAlgebra Finset.univ := by
      rw [basis_univ_eq_prod_ofFn b]; simp
    rw [hz, grassmannExp_zero, hA.pfaffian_zero, h1, b.topIntegral_basis_univ]
  | n + 1, b, A, hA => by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    have : Module.Free R M := Module.Free.of_basis b
    have : Module.Finite R M := Module.Finite.of_basis b
    let succCast : Fin (2 * n + 1) → Fin (2 * (n + 1)) := fun i ↦ Fin.cast (by omega) i.succ
    let ιb (r : Fin (2 * (n + 1))) := ExteriorAlgebra.ι R (b r)
    let ω₀ := ∑ k : Fin (2 * n + 1), A 0 (succCast k) • (ιb 0 * ιb (succCast k))
    let ω' := ∑ u : Fin (2 * n + 1), ∑ v : Fin (2 * n + 1),
      if u < v then A (succCast u) (succCast v) • (ιb (succCast u) * ιb (succCast v)) else 0
    have hsplit : (∑ r : Fin (2 * (n + 1)), ∑ s : Fin (2 * (n + 1)),
        if r < s then A r s • (ιb r * ιb s) else 0) = ω₀ + ω' := by
      let c2 : Fin (2 * n + 2) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
      rw [← Equiv.sum_comp c2 (fun r ↦ ∑ s, if r < s then A r s • (ιb r * ιb s) else 0),
        Fin.sum_univ_succ]; congr 1
      · rw [← Equiv.sum_comp c2 (fun s ↦ if c2 0 < s then A (c2 0) s • (ιb (c2 0) * ιb s) else 0),
          Fin.sum_univ_succ]; simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hpos : (0 : Fin (2 * (n + 1))) < succCast x := by rw [Fin.lt_def]; simp [succCast]
        simp only [show c2 0 = 0 from Fin.ext (by simp [c2]),
          show c2 x.succ = succCast x from Fin.ext (by simp [c2, succCast]), hpos, ↓reduceIte]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Equiv.sum_comp c2 (fun s ↦ if c2 u.succ < s then
          A (c2 u.succ) s • (ιb (c2 u.succ) * ιb s) else 0), Fin.sum_univ_succ]
        have hz : ¬ c2 u.succ < c2 0 := by rw [Fin.lt_def]; simp [c2]
        simp only [hz, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hlt : succCast u < succCast v ↔ u < v := by
          rw [Fin.lt_def, Fin.lt_def]; simp [succCast]
        simp only [show c2 u.succ = succCast u from Fin.ext (by simp [c2, succCast]),
          show c2 v.succ = succCast v from Fin.ext (by simp [c2, succCast]), hlt]
    have hω₀_even : ω₀ ∈ evenPosSubmodule R M :=
      Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _)
    have hω₀_sq : ω₀ * ω₀ = 0 := by
      let ξ := ∑ k : Fin (2 * n + 1), A 0 (succCast k) • ιb (succCast k)
      have hω₀_eq : ω₀ = ιb 0 * ξ := by simp [ω₀, ξ, Finset.mul_sum]
      have hanti : ξ * ιb 0 = -(ιb 0 * ξ) := by
        simp only [ξ, ιb, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← smul_neg, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)]
      calc ω₀ * ω₀ = ιb 0 * (ξ * ιb 0) * ξ := by rw [hω₀_eq]; simp only [mul_assoc]
        _ = -(ιb 0 * ιb 0 * (ξ * ξ)) := by rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
    have hω'_top : b.topIntegral (grassmannExp (n + 1) ω') = 0 := by
      let incl₀ : (Fin (2 * n + 1) → R) →ₗ[R] M :=
        (Pi.basisFun R (Fin (2 * n + 1))).constr R fun u ↦ b (succCast u)
      let ω'_sub : ExteriorAlgebra R (Fin (2 * n + 1) → R) :=
        ∑ u, ∑ v, if u < v then A (succCast u) (succCast v) •
          (ExteriorAlgebra.ι R (Pi.single u 1) * ExteriorAlgebra.ι R (Pi.single v 1)) else 0
      have hω'_map : ω' = ExteriorAlgebra.map incl₀ ω'_sub := by
        simp only [ω', ω'_sub, ιb, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          split_ifs <;> simp [incl₀]
      have hpow_van : ω'_sub ^ (n + 1) = 0 := pow_even_eq_zero (sum_strictUpper_even _ _) (by
        rw [Module.finrank_eq_card_basis (Pi.basisFun R (Fin (2 * n + 1))), Fintype.card_fin]
        omega)
      have hω'_deg2 : ω' ∈ ⋀[R]^2 M := Submodule.sum_mem _ fun _ _ ↦
        Submodule.sum_mem _ fun _ _ ↦ by
          split_ifs
          · exact Submodule.smul_mem _ _
              (by simpa using SetLike.mul_mem_graded (ι_mem_ext1 _) (ι_mem_ext1 _))
          · exact Submodule.zero_mem _
      rw [grassmannExp_def, map_sum]; refine Finset.sum_eq_zero fun d hd ↦ ?_; rw [map_smul]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) with rfl | hd_lt
      · rw [show ω' ^ (n + 1) = 0 by rw [hω'_map, ← map_pow, hpow_van, map_zero], map_zero,
          smul_zero]
      · have hpow_mem : ω' ^ d ∈ ⋀[R]^(2 * d) M := by
          clear hd hd_lt; induction d with
          | zero => simp
          | succ d ih =>
            rw [pow_succ, show 2 * (d + 1) = 2 * d + 2 by omega]
            exact SetLike.mul_mem_graded ih hω'_deg2
        rw [b.topIntegral_eq_zero_of_mem_exteriorPower_ne hpow_mem
          (by rw [Fintype.card_fin]; omega), smul_zero]
    rw [hsplit, grassmannExp_add (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
        hω₀_even (sum_strictUpper_even _ _), grassmannExp_one_plus_sq_zero (by omega) hω₀_sq,
      one_add_mul, map_add, hω'_top, zero_add]
    simp only [ω₀, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, hA.pfaffian_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let f_k : Fin (2 * n) → Fin (2 * (n + 1)) := fun j ↦ succCast (k.succAbove j)
    let b₂ := Pi.basisFun R (Fin (2 * n))
    let incl : (Fin (2 * n) → R) →ₗ[R] M := b₂.constr R fun j ↦ b (f_k j)
    let ω'' : ExteriorAlgebra R (Fin (2 * n) → R) := ∑ x, ∑ y,
      if x < y then (A.submatrix f_k f_k) x y •
        (ExteriorAlgebra.ι R (b₂ x) * ExteriorAlgebra.ι R (b₂ y)) else 0
    let R_k : ExteriorAlgebra R M := ∑ u, ∑ v, if u < v ∧ (u = k ∨ v = k) then
      A (succCast u) (succCast v) • (ιb (succCast u) * ιb (succCast v)) else 0
    have hsplit_k : ω' = ExteriorAlgebra.map incl ω'' + R_k := by
      let g (u v : Fin (2 * n + 1)) := if u < v ∧ u ≠ k ∧ v ≠ k then
        A (succCast u) (succCast v) • (ιb (succCast u) * ιb (succCast v)) else 0
      have h1 : ω' = (∑ u, ∑ v, g u v) + R_k := by
        simp only [ω', g, R_k, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u < v <;> by_cases huk : u = k <;> by_cases hvk : v = k <;>
          simp [huv, huk, hvk]
      have h2 : (∑ u, ∑ v, g u v) = ExteriorAlgebra.map incl ω'' := by
        rw [Fin.sum_univ_succAbove _ k, show (∑ v, g k v) = 0 from
          Finset.sum_eq_zero fun v _ ↦ by simp [g], zero_add]
        simp_rw [Fin.sum_univ_succAbove _ k, show ∀ x, g (k.succAbove x) k = 0 from fun x ↦ by
          simp [g], zero_add, ω'', map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        have hlt_iff : k.succAbove x < k.succAbove y ↔ x < y :=
          (Fin.strictMono_succAbove k).lt_iff_lt
        by_cases hxy : x < y
        · simp [g, ιb, hxy, hlt_iff.mpr hxy, Fin.succAbove_ne, f_k, incl, b₂]
        · simp [g, hxy, mt hlt_iff.mp hxy]
      rw [h1, h2]
    have hω'k_even : ExteriorAlgebra.map incl ω'' ∈ evenPosSubmodule R M := by
      simp only [ω'', map_sum]
      refine Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ ?_
      split_ifs
      · rw [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
        exact Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _)
      · rw [map_zero]; exact Submodule.zero_mem _
    have hRk_kill : ιb (succCast k) * R_k = 0 := by
      simp only [R_k, ιb, Finset.mul_sum]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with h
      · rw [mul_smul_comm]; rcases h.2 with huk | hvk
        · rw [huk, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
        · have hswap := eq_neg_of_add_eq_zero_left
            (ExteriorAlgebra.ι_add_mul_swap (R := R) (b (succCast k)) (b (succCast u)))
          rw [hvk, ← mul_assoc, hswap, neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero,
            neg_zero, smul_zero]
      · rw [mul_zero]
    have hpow_kill : ∀ d : ℕ, ιb (succCast k) * ω' ^ d =
        ιb (succCast k) * (ExteriorAlgebra.map incl ω'') ^ d := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        have hc := (commute_evenPos hω'k_even (ιb (succCast k))).symm.pow_right d
        calc ιb (succCast k) * ω' ^ (d + 1)
            = (ιb (succCast k) * (ExteriorAlgebra.map incl ω'') ^ d) *
                (ExteriorAlgebra.map incl ω'' + R_k) := by
              rw [pow_succ, ← mul_assoc, ih, mul_assoc, hsplit_k, ← mul_assoc]
          _ = (ExteriorAlgebra.map incl ω'') ^ d *
                (ιb (succCast k) * (ExteriorAlgebra.map incl ω'' + R_k)) := by
              rw [← mul_assoc, hc.eq, mul_assoc]
          _ = ιb (succCast k) * (ExteriorAlgebra.map incl ω'') ^ (d + 1) := by
              rw [mul_add, hRk_kill, add_zero, ← mul_assoc, ← hc.eq, mul_assoc, ← pow_succ]
    have hexp_kill : ιb (succCast k) * grassmannExp (n + 1) ω' =
        ιb (succCast k) * ExteriorAlgebra.map incl (grassmannExp n ω'') := by
      have hω''_van : ω'' ^ (n + 1) = 0 := pow_even_eq_zero (sum_strictUpper_even _ _)
        (by rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]; omega)
      rw [grassmannExp_def, Finset.mul_sum]; simp_rw [mul_smul_comm, hpow_kill, ← map_pow,
        ← mul_smul_comm]; rw [← Finset.mul_sum]; simp_rw [← map_smul]
      rw [← map_sum, Finset.sum_range_succ, hω''_van, smul_zero, add_zero, ← grassmannExp_def]
    rw [mul_assoc, hexp_kill, ← mul_assoc]
    have hins := topIntegral_insert_pair n b k (grassmannExp n ω'')
    dsimp only at hins; rw [hins]
    have hrec := topIntegral_grassmannExp_strictUpper_eq_pfaffian n b₂ (hA.submatrix f_k)
    dsimp only [ω'', b₂] at hrec ⊢
    rw [hrec, show (hA.submatrix f_k).pfaffian = (hA.submatrix
        (fun j : Fin (2 * n) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian from
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun _ _ ↦ rfl]
    simp only [succCast, mul_assoc]; ring

private lemma tri_add_self (p : ℕ) : p * (p - 1) / 2 + p = p * (p + 1) / 2 := by
  cases p with
  | zero => simp
  | succ q =>
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self q).two_dvd
    have h1 : (q + 1) * q = 2 * t := by rw [mul_comm, ht]
    have h2 : (q + 1) * (q + 2) = 2 * (t + (q + 1)) := by linarith
    rw [Nat.add_sub_cancel, h1, h2]; omega

private lemma ιMulti_append_interleave {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ (p : ℕ) (u v : Fin p → M),
      ExteriorAlgebra.ιMulti R p u * ExteriorAlgebra.ιMulti R p v =
        ((-1 : ℤˣ) ^ (p * (p - 1) / 2)) •
          (List.ofFn fun i : Fin p ↦ ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)).prod
  | 0, _, _ => by simp
  | p + 1, u, v => by
    have hswap : ExteriorAlgebra.ιMulti R p (Matrix.vecTail u) * ExteriorAlgebra.ι R (v 0) =
        ((-1 : ℤˣ) ^ p) •
          (ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ιMulti R p (Matrix.vecTail u)) := by
      rw [ExteriorAlgebra.ι_mul_ιMulti_anticomm (R := R) (v 0) (Matrix.vecTail u), smul_smul,
        ← pow_add, ← two_mul, pow_mul]; simp
    calc ExteriorAlgebra.ιMulti R (p + 1) u * ExteriorAlgebra.ιMulti R (p + 1) v
        = ExteriorAlgebra.ι R (u 0) *
            (ExteriorAlgebra.ιMulti R p (Matrix.vecTail u) * ExteriorAlgebra.ι R (v 0)) *
            ExteriorAlgebra.ιMulti R p (Matrix.vecTail v) := by
          rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply]
          simp only [mul_assoc]
      _ = ((-1 : ℤˣ) ^ p) • ((ExteriorAlgebra.ι R (u 0) * ExteriorAlgebra.ι R (v 0)) *
            (ExteriorAlgebra.ιMulti R p (Matrix.vecTail u) *
              ExteriorAlgebra.ιMulti R p (Matrix.vecTail v))) := by
          rw [hswap, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by
          rw [ιMulti_append_interleave p (Matrix.vecTail u) (Matrix.vecTail v), mul_smul_comm,
            smul_smul, ← pow_add, List.ofFn_succ, List.prod_cons, add_comm p, tri_add_self,
            Nat.mul_comm p (p + 1)]; rfl

private lemma sum_mat_ι_mul_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : ℕ) (c : Matrix (Fin p) (Fin p) R) (v : Fin p → M) :
    (∑ i : Fin p, ∑ j : Fin p, c i j • (ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (v j))) =
      ∑ i : Fin p, ∑ j : Fin p,
        if i < j then (c i j - c j i) • (ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (v j))
        else 0 := by
  let f (i j : Fin p) := c i j • (ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (v j))
  have hsplit : (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by
    have hdiag_i (i : Fin p) : f i i = ∑ j : Fin p, if i = j then f i j else 0 := by simp
    simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiag_i i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp
    · simp [hji.ne', not_lt_of_gt hji, hji]
  have hdiag : (∑ i : Fin p, f i i) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [f]
  rw [hsplit, hdiag, zero_add, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ if j < i then f i j else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · have hswap := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) (v j) (v i))
    simp only [f, hswap, smul_neg]; rw [sub_smul, sub_eq_add_neg]
  · rw [add_zero]

private lemma topIntegral_inl_mul_inr {R : Type*} [CommRing R] (n₁ n₂ : ℕ)
    (x : ExteriorAlgebra R (Fin n₁ → R)) (y : ExteriorAlgebra R (Fin n₂ → R)) :
    let b₁ := Pi.basisFun R (Fin n₁); let b₂ := Pi.basisFun R (Fin n₂)
    let b := Pi.basisFun R (Fin (n₁ + n₂))
    let inl : (Fin n₁ → R) →ₗ[R] (Fin (n₁ + n₂) → R) :=
      b₁.constr R fun i ↦ Pi.single (Fin.castAdd n₂ i) 1
    let inr : (Fin n₂ → R) →ₗ[R] (Fin (n₁ + n₂) → R) :=
      b₂.constr R fun j ↦ Pi.single (Fin.natAdd n₁ j) 1
    b.topIntegral (ExteriorAlgebra.map inl x * ExteriorAlgebra.map inr y) =
      b₁.topIntegral x * b₂.topIntegral y := by
  intro b₁ b₂ b inl inr
  let Lx : ExteriorAlgebra R (Fin n₁ → R) →ₗ[R] R :=
    { toFun := fun x' ↦ b.topIntegral (ExteriorAlgebra.map inl x' * ExteriorAlgebra.map inr y)
      map_add' := fun _ _ ↦ by simp [add_mul], map_smul' := fun _ _ ↦ by simp }
  rw [mul_comm (b₁.topIntegral x)]; change Lx x = (b₂.topIntegral y • b₁.topIntegral) x
  refine LinearMap.congr_fun (b₁.ExteriorAlgebra.ext fun S ↦ ?_) x
  let Ly : ExteriorAlgebra R (Fin n₂ → R) →ₗ[R] R :=
    { toFun := fun y' ↦
        b.topIntegral (ExteriorAlgebra.map inl (b₁.ExteriorAlgebra S) * ExteriorAlgebra.map inr y')
      map_add' := fun _ _ ↦ by simp [mul_add], map_smul' := fun _ _ ↦ by simp }
  have hLy : Ly y = (b₁.topIntegral (b₁.ExteriorAlgebra S) • b₂.topIntegral) y := by
    refine LinearMap.congr_fun (b₂.ExteriorAlgebra.ext fun T ↦ ?_) y
    change b.topIntegral (ExteriorAlgebra.map inl (b₁.ExteriorAlgebra S) *
        ExteriorAlgebra.map inr (b₂.ExteriorAlgebra T)) =
      b₁.topIntegral (b₁.ExteriorAlgebra S) * b₂.topIntegral (b₂.ExteriorAlgebra T)
    by_cases hST : S = Finset.univ ∧ T = Finset.univ
    · obtain ⟨rfl, rfl⟩ := hST
      rw [b₁.topIntegral_basis_univ, b₂.topIntegral_basis_univ, mul_one,
        basis_univ_eq_prod_ofFn b₁, basis_univ_eq_prod_ofFn b₂, map_list_prod, map_list_prod,
        List.map_ofFn, List.map_ofFn]
      have hl : (List.ofFn (⇑(ExteriorAlgebra.map inl) ∘ fun i ↦ ExteriorAlgebra.ι R (b₁ i))).prod =
          ExteriorAlgebra.ιMulti R n₁ (fun i ↦ b (Fin.castAdd n₂ i)) := by
        rw [ExteriorAlgebra.ιMulti_apply]
        exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp [inl, b₁, b]))
      have hr : (List.ofFn (⇑(ExteriorAlgebra.map inr) ∘ fun j ↦ ExteriorAlgebra.ι R (b₂ j))).prod =
          ExteriorAlgebra.ιMulti R n₂ (fun j ↦ b (Fin.natAdd n₁ j)) := by
        rw [ExteriorAlgebra.ιMulti_apply]
        exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ by simp [inr, b₂, b]))
      have hprod : ExteriorAlgebra.ιMulti R n₁ (fun i ↦ b (Fin.castAdd n₂ i)) *
          ExteriorAlgebra.ιMulti R n₂ (fun j ↦ b (Fin.natAdd n₁ j)) =
          b.ExteriorAlgebra Finset.univ := by
        rw [ExteriorAlgebra.ιMulti_mul_ιMulti, basis_univ_eq_prod_ofFn b,
          ← ExteriorAlgebra.ιMulti_apply]; congr 1; ext k
        by_cases hk : k.1 < n₁
        · rw [show k = Fin.castAdd n₂ ⟨k.1, hk⟩ from rfl, Fin.append_left]
        · rw [show k = Fin.natAdd n₁ ⟨k.1 - n₁, by omega⟩ from Fin.ext (by dsimp; omega),
            Fin.append_right]
      rw [hl, hr, hprod, b.topIntegral_basis_univ]
    · have hleS := Finset.card_le_univ S; have hleT := Finset.card_le_univ T
      rw [Fintype.card_fin] at hleS hleT; rw [not_and_or] at hST
      have hne : S.card + T.card < n₁ + n₂ := by
        rcases hST with hS | hT
        · have : S.card ≠ n₁ := fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h)); omega
        · have : T.card ≠ n₂ := fun h ↦ hT (Finset.eq_univ_of_card T (by simpa using h)); omega
      have hz := b.topIntegral_eq_zero_of_mem_exteriorPower_ne
        (SetLike.mul_mem_graded (map_basis_mem_exteriorPower b₁ inl S)
          (map_basis_mem_exteriorPower b₂ inr T)) (by rw [Fintype.card_fin]; omega)
      rcases hST with hS | hT
      · simp [hz, hS, b₁.topIntegral_basis_of_ne]
      · simp [hz, hT, b₂.topIntegral_basis_of_ne]
  simpa [Lx, Ly, smul_eq_mul, mul_comm] using hLy

private lemma ι_piSingle_eq_of_val {R : Type*} [CommRing R] {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : a = b) : ExteriorAlgebra.ι R (Pi.single (M := fun _ ↦ R) (⟨a, ha⟩ : Fin n) (1 : R)) =
      ExteriorAlgebra.ι R (Pi.single (M := fun _ ↦ R) (⟨b, hb⟩ : Fin n) (1 : R)) := by
  subst h; rfl

private lemma mCopy_lt {p m : ℕ} (a : Fin m) (r : Fin (2 * p)) : 2 * p * a.1 + r.1 < 2 * p * m := by
  nlinarith [a.2, r.2]

private lemma mCopy_add {p m : ℕ} : 2 * p + 2 * p * m = 2 * p * (m + 1) := by ring

private lemma topIntegral_mCopy {R : Type*} [CommRing R] (p : ℕ) :
    ∀ (m : ℕ) (f : Fin m → ExteriorAlgebra R (Fin (2 * p) → R)),
      let copyIncl (a : Fin m) : (Fin (2 * p) → R) →ₗ[R] (Fin (2 * p * m) → R) :=
        (Pi.basisFun R (Fin (2 * p))).constr R fun r ↦ Pi.single ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩ 1
      (Pi.basisFun R (Fin (2 * p * m))).topIntegral
          ((List.ofFn fun a : Fin m ↦ ExteriorAlgebra.map (copyIncl a) (f a)).prod) =
        ∏ a : Fin m, (Pi.basisFun R (Fin (2 * p))).topIntegral (f a)
  | 0, _ => by
    have h1 : (1 : ExteriorAlgebra R (Fin (2 * p * 0) → R)) =
        (Pi.basisFun R (Fin (2 * p * 0))).ExteriorAlgebra Finset.univ := by
      rw [basis_univ_eq_prod_ofFn]; simp
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty, h1,
      (Pi.basisFun R (Fin (2 * p * 0))).topIntegral_basis_univ]
  | m + 1, f => by
    intro copyIncl
    let b₁ := Pi.basisFun R (Fin (2 * p)); let b_tail := Pi.basisFun R (Fin (2 * p * m))
    let inl : (Fin (2 * p) → R) →ₗ[R] (Fin (2 * p + 2 * p * m) → R) :=
      b₁.constr R fun r ↦ Pi.single (Fin.castAdd (2 * p * m) r) 1
    let inr : (Fin (2 * p * m) → R) →ₗ[R] (Fin (2 * p + 2 * p * m) → R) :=
      b_tail.constr R fun r ↦ Pi.single (Fin.natAdd (2 * p) r) 1
    let cIso : (Fin (2 * p + 2 * p * m) → R) ≃ₗ[R] (Fin (2 * p * (m + 1)) → R) :=
      LinearEquiv.funCongrLeft R R (finCongr mCopy_add.symm)
    have hcIso (k : Fin (2 * p + 2 * p * m)) :
        cIso (Pi.single k (1 : R)) = Pi.single (Fin.cast mCopy_add k) 1 := by
      ext j; simp [cIso, LinearEquiv.funCongrLeft_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
    let tailIncl (a : Fin m) : (Fin (2 * p) → R) →ₗ[R] (Fin (2 * p * m) → R) :=
      b₁.constr R fun r ↦ Pi.single ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩ 1
    have hcomp0 : cIso.toLinearMap ∘ₗ inl = copyIncl 0 := b₁.ext fun r ↦ by
      change cIso (inl (b₁ r)) = copyIncl 0 (b₁ r)
      simp only [inl, copyIncl, b₁, Module.Basis.constr_basis, hcIso]
      exact congrArg (Pi.single · 1) (Fin.ext (by simp))
    have hcompTail (a : Fin m) : cIso.toLinearMap ∘ₗ inr ∘ₗ tailIncl a = copyIncl a.succ :=
      b₁.ext fun r ↦ by
        change cIso (inr (tailIncl a (b₁ r))) = copyIncl a.succ (b₁ r)
        have h1 : tailIncl a (b₁ r) = b_tail ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩ := by
          simp [tailIncl, b₁, b_tail]
        have h2 : inr (b_tail ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩) =
            Pi.single (Fin.natAdd (2 * p) ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩) 1 := by
          simp [inr, b_tail]
        rw [h1, h2, hcIso]; simp only [copyIncl, b₁, Module.Basis.constr_basis]
        exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; ring))
    have hprod_eq : (List.ofFn fun a : Fin (m + 1) ↦ ExteriorAlgebra.map (copyIncl a) (f a)).prod =
        ExteriorAlgebra.map cIso.toLinearMap (ExteriorAlgebra.map inl (f 0) *
          ExteriorAlgebra.map inr
            (List.ofFn fun a : Fin m ↦ ExteriorAlgebra.map (tailIncl a) (f a.succ)).prod) := by
      rw [List.ofFn_succ, List.prod_cons, map_mul, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map, hcomp0]; congr 1
      simp only [map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun a ↦ ?_))
      change _ = (ExteriorAlgebra.map cIso.toLinearMap).comp
        ((ExteriorAlgebra.map inr).comp (ExteriorAlgebra.map (tailIncl a))) (f a.succ)
      rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, hcompTail]
    rw [hprod_eq, topIntegral_finCongr mCopy_add, topIntegral_inl_mul_inr,
      topIntegral_mCopy p m (fun a ↦ f a.succ), Fin.prod_univ_succ]

private lemma topIntegral_grassmannExp_transQuadAction {R : Type*} [CommRing R] [Algebra ℚ R]
    (p m : ℕ) (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    (Pi.basisFun R (Fin (2 * p * m))).topIntegral
        (grassmannExp (p * m) (transQuadAction p m kBar k kTilde)) =
      (-1 : R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_pfaffianSourceMat p kBar k kTilde).pfaffian ^ m := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  let b_copy := Pi.basisFun R (Fin (2 * p))
  let copyIncl (a : Fin m) : (Fin (2 * p) → R) →ₗ[R] (Fin (2 * p * m) → R) :=
    b_copy.constr R fun r ↦ Pi.single ⟨2 * p * a.1 + r.1, mCopy_lt a r⟩ 1
  let act1 : ExteriorAlgebra R (Fin (2 * p) → R) := ∑ i : Fin p, ∑ j : Fin p,
    (kBar i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1, by omega⟩ 1)) +
      k i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1 + 1, by omega⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ 1)) +
      kTilde i j • (ExteriorAlgebra.ι R (Pi.single ⟨2 * i.1, by omega⟩ 1) *
        ExteriorAlgebra.ι R (Pi.single ⟨2 * j.1 + 1, by omega⟩ 1)))
  have hact_split : transQuadAction p m kBar k kTilde =
      ∑ a : Fin m, ExteriorAlgebra.map (copyIncl a) act1 := by
    have hc1 (a : Fin m) (i : Fin p) : copyIncl a (Pi.single ⟨2 * i.1, by omega⟩ (1 : R)) =
        Pi.single ⟨2 * (a.1 * p + i.1), copyIdx_even_lt a i⟩ 1 := by
      rw [← Pi.basisFun_apply R (Fin (2 * p)) ⟨2 * i.1, by omega⟩, Module.Basis.constr_basis]
      exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; ring))
    have hc2 (a : Fin m) (i : Fin p) : copyIncl a (Pi.single ⟨2 * i.1 + 1, by omega⟩ (1 : R)) =
        Pi.single ⟨2 * (a.1 * p + i.1) + 1, copyIdx_odd_lt a i⟩ 1 := by
      rw [← Pi.basisFun_apply R (Fin (2 * p)) ⟨2 * i.1 + 1, by omega⟩, Module.Basis.constr_basis]
      exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; ring))
    have swap3 (f : Fin m → Fin p → Fin p → ExteriorAlgebra R (Fin (2 * p * m) → R)) :
        (∑ a, ∑ i, ∑ j, f a i j) = ∑ i, ∑ j, ∑ a, f a i j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp only [act1, map_sum, map_add, map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hc1, hc2,
      transQuadAction]; simp_rw [Finset.sum_add_distrib, Finset.smul_sum]; congr 1
    · congr 1 <;> exact (swap3 _).symm
    · exact (swap3 _).symm
  have hact1_even : act1 ∈ evenPosSubmodule R (Fin (2 * p) → R) := Submodule.sum_mem _ fun _ _ ↦
    Submodule.sum_mem _ fun _ _ ↦ Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _))
      (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _)))
      (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _))
  have hcopy_even (a : Fin m) : ExteriorAlgebra.map (copyIncl a) act1 ∈
      evenPosSubmodule R (Fin (2 * p * m) → R) := by
    simp only [act1, map_sum, map_add, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
    exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _))
        (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _)))
      (Submodule.smul_mem _ _ (ι_mul_ι_mem_evenPos _ _))
  have hrank : Module.finrank R (Fin (2 * p * m) → R) ≤ 2 * (p * m) := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun R (Fin (2 * p * m))), Fintype.card_fin,
      Nat.mul_assoc]
  have hexp_pm : grassmannExp (p * m) (transQuadAction p m kBar k kTilde) =
      (List.ofFn fun a : Fin m ↦
        ExteriorAlgebra.map (copyIncl a) (grassmannExp (p * m) act1)).prod := by
    rw [hact_split, grassmannExp_sum_fin hrank _ hcopy_even]; simp_rw [grassmannExp_map]
  have hsingle : b_copy.topIntegral (grassmannExp p act1) = (-1 : R) ^ (p * (p + 1) / 2) *
      (isAlternating_pfaffianSourceMat p kBar k kTilde).pfaffian := by
    let K := pfaffianSourceMat p kBar k kTilde
    let hK := isAlternating_pfaffianSourceMat p kBar k kTilde
    let eSum : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (by omega))
    let b' := b_copy.reindex (eSum.symm.trans (interleaveEquiv p)).symm
    let ιb (r : Fin (2 * p)) := ExteriorAlgebra.ι R (b' r)
    have he_inl (i : Fin p) : b' (eSum (Sum.inl i)) = Pi.single ⟨2 * i.1, by omega⟩ 1 := by
      simp [b', b_copy]
    have he_inr (j : Fin p) : b' (eSum (Sum.inr j)) = Pi.single ⟨2 * j.1 + 1, by omega⟩ 1 := by
      simp [b', b_copy]
    have hK_strict : act1 = ∑ r, ∑ s, if r < s then (-K) r s • (ιb r * ιb s) else 0 := by
      have he_inv (x : Fin p ⊕ Fin p) :
          finSumFinEquiv.symm (Fin.cast (by omega : 2 * p = p + p) (eSum x)) = x := by
        dsimp [eSum]; simp
      have hK_ll {i j : Fin p} : K (eSum (Sum.inl i)) (eSum (Sum.inl j)) = kBar j i - kBar i j := by
        dsimp [K, pfaffianSourceMat]; simp [he_inv]
      have hK_rr {i j : Fin p} : K (eSum (Sum.inr i)) (eSum (Sum.inr j)) = k j i - k i j := by
        dsimp [K, pfaffianSourceMat]; simp [he_inv]
      have hK_lr {i j : Fin p} : K (eSum (Sum.inl i)) (eSum (Sum.inr j)) = -kTilde i j := by
        dsimp [K, pfaffianSourceMat]; simp [he_inv]
      have hlt_ll (i j : Fin p) : eSum (Sum.inl i) < eSum (Sum.inl j) ↔ i < j := by
        rw [Fin.lt_def, Fin.lt_def]; simp [eSum]
      have hlt_rr (i j : Fin p) : eSum (Sum.inr i) < eSum (Sum.inr j) ↔ i < j := by
        rw [Fin.lt_def, Fin.lt_def]; simp [eSum]
      have hlt_lr (i j : Fin p) : eSum (Sum.inl i) < eSum (Sum.inr j) := by
        rw [Fin.lt_def]; simp [eSum]; omega
      have hlt_rl (i j : Fin p) : ¬ eSum (Sum.inr i) < eSum (Sum.inl j) := by
        rw [Fin.lt_def]; simp [eSum]; omega
      let t (r s : Fin (2 * p)) := if r < s then (-K) r s • (ιb r * ιb s) else 0
      have hsum2 : (∑ r, ∑ s, t r s) = (∑ i, ∑ j, t (eSum (Sum.inl i)) (eSum (Sum.inl j))) +
          (∑ i, ∑ j, t (eSum (Sum.inl i)) (eSum (Sum.inr j))) +
          (∑ i, ∑ j, t (eSum (Sum.inr i)) (eSum (Sum.inl j))) +
          (∑ i, ∑ j, t (eSum (Sum.inr i)) (eSum (Sum.inr j))) := by
        rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
        simp_rw [fun r ↦ (Equiv.sum_comp eSum (t r)).symm, Fintype.sum_sum_type,
          Finset.sum_add_distrib]; abel
      have h0 : (∑ i : Fin p, ∑ j : Fin p, t (eSum (Sum.inr i)) (eSum (Sum.inl j))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [t, hlt_rl i j]
      have h1 : (∑ i : Fin p, ∑ j : Fin p, t (eSum (Sum.inl i)) (eSum (Sum.inl j))) =
          ∑ i : Fin p, ∑ j : Fin p, kBar i j • (ιb (eSum (Sum.inl i)) * ιb (eSum (Sum.inl j))) := by
        rw [sum_mat_ι_mul_ι p kBar (fun i ↦ b' (eSum (Sum.inl i)))]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i < j
        · simp only [t, (hlt_ll i j).mpr hij, hij, ↓reduceIte, Matrix.neg_apply, hK_ll,
            neg_sub]; rfl
        · simp [t, mt (hlt_ll i j).mp hij, hij]
      have h2 : (∑ i : Fin p, ∑ j : Fin p, t (eSum (Sum.inr i)) (eSum (Sum.inr j))) =
          ∑ i : Fin p, ∑ j : Fin p, k i j • (ιb (eSum (Sum.inr i)) * ιb (eSum (Sum.inr j))) := by
        rw [sum_mat_ι_mul_ι p k (fun i ↦ b' (eSum (Sum.inr i)))]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i < j
        · simp only [t, (hlt_rr i j).mpr hij, hij, ↓reduceIte, Matrix.neg_apply, hK_rr,
            neg_sub]; rfl
        · simp [t, mt (hlt_rr i j).mp hij, hij]
      have h3 : (∑ i : Fin p, ∑ j : Fin p, t (eSum (Sum.inl i)) (eSum (Sum.inr j))) =
          ∑ i : Fin p, ∑ j : Fin p, kTilde i j • (ιb (eSum (Sum.inl i)) * ιb (eSum (Sum.inr j))) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp [t, ιb, hlt_lr i j, hK_lr]
      change _ = ∑ r, ∑ s, t r s; rw [hsum2, h0, h1, h2, h3, add_zero]
      simp only [act1, ιb, ← he_inl, ← he_inr, Finset.sum_add_distrib]; abel
    have hb'_top := topIntegral_grassmannExp_strictUpper_eq_pfaffian p b' hK.neg
    rw [← hK_strict, hK.pfaffian_neg] at hb'_top
    have h_univ : b'.ExteriorAlgebra Finset.univ =
        ((-1 : ℤˣ) ^ (p * (p - 1) / 2)) • b_copy.ExteriorAlgebra Finset.univ := by
      rw [basis_univ_eq_prod_ofFn b', basis_univ_eq_prod_ofFn b_copy,
        ← ExteriorAlgebra.ιMulti_apply]
      have hsplit_u : ExteriorAlgebra.ιMulti R (2 * p) b' =
          ExteriorAlgebra.ιMulti R p (fun i ↦ b' (eSum (Sum.inl i))) *
            ExteriorAlgebra.ιMulti R p (fun j ↦ b' (eSum (Sum.inr j))) := by
        rw [ExteriorAlgebra.ιMulti_mul_ιMulti]; refine ιMulti_cast_eq (by omega) b' _ fun r ↦ ?_
        by_cases hr : r.1 < p
        · rw [show Fin.cast (by omega : 2 * p = p + p) r = Fin.castAdd p ⟨r.1, hr⟩ from rfl,
            Fin.append_left]; rfl
        · rw [show Fin.cast (by omega : 2 * p = p + p) r =
              Fin.natAdd p ⟨r.1 - p, by omega⟩ from Fin.ext (by dsimp; omega), Fin.append_right]
          congr 1; exact Fin.ext (by simp [eSum]; omega)
      rw [hsplit_u, ιMulti_append_interleave]; congr 1
      rw [list_ofFn_prod_pair p (fun k ↦ ExteriorAlgebra.ι R (b_copy k))]
      exact congrArg List.prod (congrArg List.ofFn
        (funext fun i ↦ by rw [he_inl i, he_inr i]; simp [b_copy]))
    have hb_vs_b' : ∀ z, b'.topIntegral z =
        ((-1 : R) ^ (p * (p - 1) / 2)) * b_copy.topIntegral z := fun z ↦ by
      change (b'.topIntegral : _ →ₗ[R] R) z = ((-1 : R) ^ (p * (p - 1) / 2) • b_copy.topIntegral) z
      refine LinearMap.congr_fun (b'.ExteriorAlgebra.ext fun S ↦ ?_) z
      change b'.topIntegral (b'.ExteriorAlgebra S) =
        (-1 : R) ^ (p * (p - 1) / 2) * b_copy.topIntegral (b'.ExteriorAlgebra S)
      by_cases hS : S = Finset.univ
      · subst hS; rw [b'.topIntegral_basis_univ, h_univ, Units.smul_def, map_zsmul,
          b_copy.topIntegral_basis_univ, zsmul_eq_mul, mul_one]
        simp [← pow_add, ← two_mul, pow_mul]
      · have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle
        have hne : S.card ≠ 2 * p := fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h))
        have hmem : b'.ExteriorAlgebra S ∈ ⋀[R]^S.card (Fin (2 * p) → R) := by
          rw [ExteriorAlgebra.basis_apply_ofCard b' rfl]
          exact ExteriorAlgebra.ιMulti_range R _ ⟨_, rfl⟩
        rw [b'.topIntegral_basis_of_ne hS, b_copy.topIntegral_eq_zero_of_mem_exteriorPower_ne
          hmem (by rw [Fintype.card_fin]; omega), mul_zero]
    rw [hb_vs_b'] at hb'_top
    have hsq : (-1 : R) ^ (p * (p - 1) / 2) * (-1 : R) ^ (p * (p - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc b_copy.topIntegral (grassmannExp p act1)
        = (-1 : R) ^ (p * (p - 1) / 2) *
            ((-1 : R) ^ (p * (p - 1) / 2) * b_copy.topIntegral (grassmannExp p act1)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : R) ^ (p * (p - 1) / 2) * ((-1 : R) ^ p * hK.pfaffian) := by rw [hb'_top]
      _ = (-1 : R) ^ (p * (p + 1) / 2) * hK.pfaffian := by rw [← mul_assoc, ← pow_add, tri_add_self]
  cases m with
  | zero =>
    have h1 : (1 : ExteriorAlgebra R (Fin 0 → R)) =
        (Pi.basisFun R (Fin 0)).ExteriorAlgebra Finset.univ := by
      rw [basis_univ_eq_prod_ofFn]; simp
    rw [show transQuadAction p 0 kBar k kTilde = 0 by simp [transQuadAction], Nat.mul_zero,
      grassmannExp_zero, h1, (Pi.basisFun R (Fin 0)).topIntegral_basis_univ]; simp
  | succ m =>
    have hact1_trunc : grassmannExp (p * (m + 1)) act1 = grassmannExp p act1 := by
      rw [grassmannExp_def, grassmannExp_def]; symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
        (Nat.le_mul_of_pos_right p (Nat.succ_pos m)))) fun d _ hnot ↦ ?_
      have hd_gt : p < d :=
        Nat.lt_of_not_le (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hnot)
      rw [pow_even_eq_zero hact1_even (by
        rw [Module.finrank_eq_card_basis b_copy, Fintype.card_fin]; omega), smul_zero]
    rw [hexp_pm]; simp_rw [hact1_trunc]
    rw [topIntegral_mCopy p (m + 1) (fun _ ↦ grassmannExp p act1), Finset.prod_const,
      Finset.card_fin, hsingle, mul_pow, ← pow_mul]; congr 2
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self p).two_dvd
    have h1 : p * (p + 1) / 2 = t := by rw [ht, Nat.mul_div_right _ (by decide)]
    have h2 : (m + 1) * p * (p + 1) / 2 = t * (m + 1) := by
      rw [mul_assoc, ht, show (m + 1) * (2 * t) = 2 * (t * (m + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    rw [h1, h2]

/-- **Pfaffian–Berezin identity (`main.tex:957-973`)**:
`Z_{⊥,2}(kBar, k, kTilde) = (-1)^(m * p * (p + 1) / 2) * (Pf K)^m`. -/
theorem transQuadPartition_eq_sign_mul_pfaffian_pow (p m : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) ℝ) :
    transQuadPartition p m kBar k kTilde =
      (-1 : ℝ) ^ (m * p * (p + 1) / 2) *
        (isAlternating_pfaffianSourceMat p kBar k kTilde).pfaffian ^ m := by
  rw [transQuadPartition_def]
  exact topIntegral_grassmannExp_transQuadAction p m kBar k kTilde

/-- Ring-polymorphic transverse-copy quadratic partition function `Z_{⊥,2}` over any
commutative `ℚ`-algebra `R` (used with polynomial coupling rings). -/
def transQuadPartitionRing {R : Type*} [CommRing R] [Algebra ℚ R] (p m : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) : R :=
  (Pi.basisFun R (Fin (2 * p * m))).topIntegral
    (grassmannExp (p * m) (transQuadAction p m kBar k kTilde))

/-- Definitional unfolding of `transQuadPartitionRing`. -/
theorem transQuadPartitionRing_def {R : Type*} [CommRing R] [Algebra ℚ R] (p m : ℕ)
    (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    transQuadPartitionRing p m kBar k kTilde =
      (Pi.basisFun R (Fin (2 * p * m))).topIntegral
        (grassmannExp (p * m) (transQuadAction p m kBar k kTilde)) := by rfl

/-- Ring-polymorphic Pfaffian–Berezin identity (`main.tex:957-973`) over `R`. -/
theorem transQuadPartitionRing_eq_sign_mul_pfaffian_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (p m : ℕ) (kBar k kTilde : Matrix (Fin p) (Fin p) R) :
    transQuadPartitionRing p m kBar k kTilde =
      (-1 : R) ^ (m * p * (p + 1) / 2) *
        (isAlternating_pfaffianSourceMat p kBar k kTilde).pfaffian ^ m := by
  rw [transQuadPartitionRing_def]
  exact topIntegral_grassmannExp_transQuadAction p m kBar k kTilde

private lemma pm_assoc {p m : ℕ} : 2 * (p * m) = 2 * p * m := by ring

/-- Normalization of the free quadratic transverse partition function:
`Z_{⊥,2}(0, 0, I_p) = 1`. -/
theorem transQuadPartition_free_eq_one (p m : ℕ) : transQuadPartition p m 0 0 1 = 1 := by
  rw [transQuadPartition_def]
  let cIso : (Fin (2 * (p * m)) → ℝ) ≃ₗ[ℝ] (Fin (2 * p * m) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr pm_assoc.symm)
  have hcIso (k : Fin (2 * (p * m))) :
      cIso.toLinearMap (Pi.single k (1 : ℝ)) = Pi.single (Fin.cast pm_assoc k) 1 := by
    ext j; simp [cIso, LinearEquiv.funCongrLeft_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
  let eIdx : Fin m × Fin p ≃ Fin (p * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m p))
  have hact_map : ExteriorAlgebra.map cIso.toLinearMap
      (∑ r : Fin (p * m), ∑ s : Fin (p * m),
        (1 : Matrix (Fin (p * m)) (Fin (p * m)) ℝ) r s •
          (ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * r.1, by omega⟩ 1) *
            ExteriorAlgebra.ι ℝ (Pi.single ⟨2 * s.1 + 1, by omega⟩ 1))) =
      transQuadAction p m (0 : Matrix (Fin p) (Fin p) ℝ) 0 1 := by
    simp only [map_sum, map_smul, map_mul, ExteriorAlgebra.map_apply_ι]
    have hdiag : (∑ r : Fin (p * m), ∑ s : Fin (p * m),
        (1 : Matrix (Fin (p * m)) (Fin (p * m)) ℝ) r s •
          (ExteriorAlgebra.ι ℝ (cIso.toLinearMap (Pi.single ⟨2 * r.1, by omega⟩ 1)) *
            ExteriorAlgebra.ι ℝ (cIso.toLinearMap (Pi.single ⟨2 * s.1 + 1, by omega⟩ 1)))) =
        ∑ r : Fin (p * m),
          ExteriorAlgebra.ι ℝ (Pi.single (Fin.cast pm_assoc ⟨2 * r.1, by omega⟩) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (Fin.cast pm_assoc ⟨2 * r.1 + 1, by omega⟩) 1) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [Ne.symm hs])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp [hcIso]
    have hswap : (∑ r : Fin (p * m),
          ExteriorAlgebra.ι ℝ (Pi.single (Fin.cast pm_assoc ⟨2 * r.1, by omega⟩) 1) *
            ExteriorAlgebra.ι ℝ (Pi.single (Fin.cast pm_assoc ⟨2 * r.1 + 1, by omega⟩) 1)) =
        ∑ x : Fin m × Fin p,
          ExteriorAlgebra.ι ℝ (Pi.single (M := fun _ ↦ ℝ)
            ⟨2 * (x.1.1 * p + x.2.1), copyIdx_even_lt x.1 x.2⟩ (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single (M := fun _ ↦ ℝ)
            ⟨2 * (x.1.1 * p + x.2.1) + 1, copyIdx_odd_lt x.1 x.2⟩ (1 : ℝ)) := by
      refine (Fintype.sum_equiv eIdx _ _ fun x ↦ ?_).symm
      have hval : (eIdx x).1 = x.1.1 * p + x.2.1 := by simp [eIdx, finProdFinEquiv]; ring
      congr 1 <;> exact ι_piSingle_eq_of_val _ _ (by simp [hval])
    rw [hdiag, hswap, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [transQuadAction, Matrix.zero_apply, zero_smul, zero_add, Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  rw [← hact_map, ← grassmannExp_map, topIntegral_finCongr pm_assoc,
    ← fermiDetBerezin_def (p * m) (1 : Matrix (Fin (p * m)) (Fin (p * m)) ℝ),
    fermiDetBerezin_eq_det, Matrix.det_one]

/-- **Erratum 1 (`main.tex:972`)**: at `p = 5, m = 1` (`N = 6`) and free couplings `(0, 0, I_5)`,
`(Pf K)^1 = -1 ≠ 1 = Z_{⊥,2}(0, 0, I_5)`, refuting the omitted `(-1)^(m * p * (p + 1) / 2)`
sign factor. -/
theorem erratum1_pfaffian_sign_counterexample :
    (isAlternating_pfaffianSourceMat 5 (0 : Matrix (Fin 5) (Fin 5) ℝ) 0 1).pfaffian ^ 1 = -1 ∧
      (isAlternating_pfaffianSourceMat 5 (0 : Matrix (Fin 5) (Fin 5) ℝ) 0 1).pfaffian ^ 1 ≠
        transQuadPartition 5 1 0 0 1 := by
  have h1 := transQuadPartition_eq_sign_mul_pfaffian_pow 5 1 (0 : Matrix (Fin 5) (Fin 5) ℝ) 0 1
  rw [transQuadPartition_free_eq_one 5 1] at h1; norm_num at h1
  have hpf : (isAlternating_pfaffianSourceMat 5 (0 : Matrix (Fin 5) (Fin 5) ℝ) 0 1).pfaffian ^ 1 =
      -1 := by linarith
  refine ⟨hpf, ?_⟩
  rw [hpf, transQuadPartition_free_eq_one]; norm_num

end

end PfaffianBerezin

end Papers.arxiv_2510_20398
