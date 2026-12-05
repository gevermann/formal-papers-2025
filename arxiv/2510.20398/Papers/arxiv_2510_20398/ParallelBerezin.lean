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

public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Papers.arxiv_2510_20398.ParallelDeterminant

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Parallel Grassmann Berezin Integral, Super-Determinant, and Erratum 3

Formalization of the parallel Grassmann Berezin integration with transverse shifts via Künneth
integration, the parallel super-determinant factor, and the formal counterexample for Erratum 3
(`arXiv:2510.20398v1`):

* Interleaved parallel Berezin space `ParGrassmannSpace` and basis `parGrassmannBasis`,
  quadratic action `parGrassmannAction` with transverse shift `xPerp`, and terminating Grassmann
  exponential `parGrassmannExp`.
* Künneth Berezin integral `prodFiberIntegral_parGrassmannExp_mul` and `berezinParWithShift`
  showing independence of `xPerp` and cancellation against `|(gramMatrix v).det| ^ p`
  (`inv_gramDet_mul_berezinParWithShift`, `inv_gramDet_mul_berezinParWithShift_tildeG`).
* Parallel super-determinant `abs_det_parMtilde_div_gram` and `abs_det_parMtilde_div_gram_tildeG`.
* Concrete Erratum 3 counterexample `erratum3_intpsiparafinal_counterexample` and intended-domain
  witness `stdFrame3_parallelTransverse_witness` on `stdFrame3`.

## Main declarations

* `Papers.arxiv_2510_20398.ParGrassmannSpace`,
  `Papers.arxiv_2510_20398.parGrassmannBasis`,
  `Papers.arxiv_2510_20398.parGrassmannBasis_exteriorAlgebra_univ`,
  `Papers.arxiv_2510_20398.parGrassmannAction`,
  `Papers.arxiv_2510_20398.parGrassmannExp`
* `Papers.arxiv_2510_20398.prodFiberIntegral_parGrassmannExp_mul`,
  `Papers.arxiv_2510_20398.berezinParWithShift`,
  `Papers.arxiv_2510_20398.berezinParWithShift_eq_det`,
  `Papers.arxiv_2510_20398.inv_gramDet_mul_berezinParWithShift`,
  `Papers.arxiv_2510_20398.inv_gramDet_mul_berezinParWithShift_tildeG`
* `Papers.arxiv_2510_20398.abs_det_parMtilde_div_gram`,
  `Papers.arxiv_2510_20398.abs_det_parMtilde_div_gram_tildeG`
* `Papers.arxiv_2510_20398.erratum3_intpsiparafinal_counterexample`,
  `Papers.arxiv_2510_20398.stdFrame3_parallelTransverse_witness`

## Source correspondence

* `arXiv:2510.20398v1`, `sec:psiintegrals` (`main.tex:773–897`), `sec:nft`
  (`main.tex:1546–1569`), and Appendix A.1 (`main.tex:2147–2150`).

## Formalization Notes

* Erratum 3 (`arXiv:2510.20398v1`, `main.tex:1554`, `eq:intpsiparafinal`): the source writes
  `2^{p - 1} (p - 2) Δ` instead of `2^{p - 1} (p - 2) |Δ|`. On `stdFrame3` (`p = N = 3, β = 1`),
  `Δ = -1 < 0`, so the super-determinant is `4 ≠ -4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Matrix

/-! ### Parallel Grassmann Integral with Transverse Shift (`KunnethIntegration`) -/

/-- Underlying space `(Fin p × Fin p → ℝ) × (Fin p × Fin p → ℝ)` of parallel fermions. -/
abbrev ParGrassmannSpace (p : ℕ) : Type := (Fin p × Fin p → ℝ) × (Fin p × Fin p → ℝ)

private def parGrassmannIndexEquiv (p : ℕ) :
    (Fin p × Fin p) ⊕ (Fin p × Fin p) ≃ Fin (2 * (p * p)) where
  toFun := Sum.elim
    (fun a ↦ ⟨2 * (finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩)
    (fun a ↦ ⟨2 * (finProdFinEquiv a).val + 1, by have := (finProdFinEquiv a).isLt; omega⟩)
  invFun m := let k : Fin (p * p) := ⟨m.val / 2, by have := m.isLt; omega⟩
    if m.val % 2 = 0 then Sum.inl (finProdFinEquiv.symm k) else Sum.inr (finProdFinEquiv.symm k)
  left_inv := by
    rintro (a | a) <;> dsimp only [Sum.elim]
    · have hk : (⟨(2 * (finProdFinEquiv a).val) / 2, by
          have := (finProdFinEquiv a).isLt; omega⟩ : Fin (p * p)) = finProdFinEquiv a :=
        Fin.ext (by dsimp; omega)
      simp only [Nat.mul_mod_right, ↓reduceIte, hk, Equiv.symm_apply_apply]
    · have hk : (⟨(2 * (finProdFinEquiv a).val + 1) / 2, by
          have := (finProdFinEquiv a).isLt; omega⟩ : Fin (p * p)) = finProdFinEquiv a :=
        Fin.ext (by dsimp; omega)
      simp only [show (2 * (finProdFinEquiv a).val + 1) % 2 ≠ 0 by omega, ↓reduceIte, hk,
        Equiv.symm_apply_apply]
  right_inv m := by
    dsimp only; split_ifs <;>
      (ext; dsimp; rw [finProdFinEquiv.apply_symm_apply]; dsimp; omega)

/-- Interleaved Berezin basis on `ParGrassmannSpace p` (`eq:fermi-measure-convention`). -/
def parGrassmannBasis (p : ℕ) : Module.Basis (Fin (2 * (p * p))) ℝ (ParGrassmannSpace p) :=
  ((Pi.basisFun ℝ (Fin p × Fin p)).prod (Pi.basisFun ℝ (Fin p × Fin p))).reindex
    (parGrassmannIndexEquiv p)

/-- Even basis vectors of `parGrassmannBasis` are `(Pi.single a 1, 0)`. -/
theorem parGrassmannBasis_apply_even (p : ℕ) (a : Fin p × Fin p) :
    parGrassmannBasis p
        ⟨2 * (finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩ =
      (Pi.single a 1, 0) := by
  rw [parGrassmannBasis, Module.Basis.reindex_apply,
    show (⟨2 * (finProdFinEquiv a).val, by have := (finProdFinEquiv a).isLt; omega⟩ :
      Fin (2 * (p * p))) = parGrassmannIndexEquiv p (.inl a) from rfl,
    Equiv.symm_apply_apply (parGrassmannIndexEquiv p) (.inl a)]
  simp [Module.Basis.prod_apply, Pi.basisFun_apply]

/-- Odd basis vectors of `parGrassmannBasis` are `(0, Pi.single a 1)`. -/
theorem parGrassmannBasis_apply_odd (p : ℕ) (a : Fin p × Fin p) :
    parGrassmannBasis p
        ⟨2 * (finProdFinEquiv a).val + 1, by have := (finProdFinEquiv a).isLt; omega⟩ =
      (0, Pi.single a 1) := by
  rw [parGrassmannBasis, Module.Basis.reindex_apply,
    show (⟨2 * (finProdFinEquiv a).val + 1, by have := (finProdFinEquiv a).isLt; omega⟩ :
      Fin (2 * (p * p))) = parGrassmannIndexEquiv p (.inr a) from rfl,
    Equiv.symm_apply_apply (parGrassmannIndexEquiv p) (.inr a)]
  simp [Module.Basis.prod_apply, Pi.basisFun_apply]

private lemma list_map_finRange_two_mul {A : Type*} [Monoid A] (n : ℕ) (f : Fin (2 * n) → A) :
    ((List.finRange (2 * n)).map f).prod = ((List.finRange n).map fun k ↦
      f ⟨2 * k.val, by omega⟩ * f ⟨2 * k.val + 1, by omega⟩).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : (List.finRange (2 * (n + 1))).map f =
        ((List.finRange (2 * n)).map fun k ↦ f ⟨k.val, by omega⟩) ++
          [f ⟨2 * n, by omega⟩, f ⟨2 * n + 1, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      rcases lt_or_ge i (2 * n) with hi' | hi'
      · rw [List.getElem_append_left (by simp [hi']), List.getElem_map, List.getElem_map,
          List.getElem_finRange, List.getElem_finRange]; rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange] at hi ⊢
        rcases (show i = 2 * n ∨ i = 2 * n + 1 by omega) with rfl | rfl <;> simp
    rw [hL, List.prod_append, ih (fun k ↦ f ⟨k.val, by omega⟩), List.finRange_succ_last,
      List.map_append, List.map_map, List.map_singleton, List.prod_append]
    simp only [List.prod_cons, List.prod_nil, mul_one, Fin.val_last]; rfl

/-- Top exterior basis element `(parGrassmannBasis p).ExteriorAlgebra Finset.univ` equals
`∏_k ψ̄_k * ψ_k`. -/
theorem parGrassmannBasis_exteriorAlgebra_univ (p : ℕ) :
    (parGrassmannBasis p).ExteriorAlgebra Finset.univ = ((List.finRange (p * p)).map fun k ↦
      ExteriorAlgebra.ι ℝ (Pi.single (finProdFinEquiv.symm k) (1 : ℝ), (0 : Fin p × Fin p → ℝ)) *
        ExteriorAlgebra.ι ℝ
          ((0 : Fin p × Fin p → ℝ), Pi.single (finProdFinEquiv.symm k) (1 : ℝ))).prod := by
  rw [(parGrassmannBasis p).exteriorAlgebra_eq_prod_map_sort, Fin.sort_univ, List.map_map,
    list_map_finRange_two_mul]
  refine congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)
  have h1 := parGrassmannBasis_apply_even p (finProdFinEquiv.symm k)
  have h2 := parGrassmannBasis_apply_odd p (finProdFinEquiv.symm k)
  simp only [finProdFinEquiv.apply_symm_apply] at h1 h2
  simp only [Function.comp_apply, h1, h2]

private def leftDegLe (M W : Type*) [AddCommGroup M] [Module ℝ M]
    [AddCommGroup W] [Module ℝ W] (d : ℕ) : Submodule ℝ (ExteriorAlgebra ℝ (M × W)) :=
  ⨆ k : Fin (d + 1), Submodule.map₂ (LinearMap.mul ℝ (ExteriorAlgebra ℝ (M × W)))
    (Submodule.map (ExteriorAlgebra.map (LinearMap.inl ℝ M W)).toLinearMap (⋀[ℝ]^(k.val) M))
    (Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℝ M W)).toLinearMap ⊤)

private lemma leftDegLe_mono {M W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup W] [Module ℝ W] {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    leftDegLe M W d₁ ≤ leftDegLe M W d₂ := iSup_le fun k ↦ le_iSup_of_le ⟨k.val, by omega⟩ le_rfl

private lemma map_inl_mul_map_inr_mem_leftDegLe {M W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup W] [Module ℝ W] {k d : ℕ} (hk : k ≤ d) {α : ExteriorAlgebra ℝ M}
    (hα : α ∈ ⋀[ℝ]^k M) (β : ExteriorAlgebra ℝ W) :
    ExteriorAlgebra.map (LinearMap.inl ℝ M W) α * ExteriorAlgebra.map (LinearMap.inr ℝ M W) β ∈
      leftDegLe M W d :=
  Submodule.mem_iSup_of_mem ⟨k, Nat.lt_succ_of_le hk⟩
    (Submodule.apply_mem_map₂ (LinearMap.mul ℝ _)
      (Submodule.mem_map_of_mem hα) (Submodule.mem_map_of_mem trivial))

private lemma map_inr_mul_map_inl {M W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup W] [Module ℝ W] {k : ℕ} {α : ExteriorAlgebra ℝ M} (hα : α ∈ ⋀[ℝ]^k M)
    (β : ExteriorAlgebra ℝ W) : ∃ β' : ExteriorAlgebra ℝ W,
      ExteriorAlgebra.map (LinearMap.inr ℝ M W) β * ExteriorAlgebra.map (LinearMap.inl ℝ M W) α =
        ExteriorAlgebra.map (LinearMap.inl ℝ M W) α *
          ExteriorAlgebra.map (LinearMap.inr ℝ M W) β' := by
  have hmem : ExteriorAlgebra.map (LinearMap.inl ℝ M W) α ∈ ⋀[ℝ]^k (M × W) :=
    exteriorPower.coe_map (LinearMap.inl ℝ M W) ⟨α, hα⟩ ▸
      (exteriorPower.map k (LinearMap.inl ℝ M W) ⟨α, hα⟩).prop
  have hinv := TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hmem
  induction β using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap ℝ _ r, by simp [Algebra.commutes]⟩
  | ι w => exact ⟨(-1 : ℝ) ^ k • ExteriorAlgebra.ι ℝ w, by
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.ι_mul_eq_involute_mul, hinv,
        smul_mul_assoc, map_smul, ExteriorAlgebra.map_apply_ι, mul_smul_comm]⟩
  | mul x y ihx ihy =>
    obtain ⟨x', hx'⟩ := ihx; obtain ⟨y', hy'⟩ := ihy
    exact ⟨x' * y', by rw [map_mul, mul_assoc, hy', ← mul_assoc, hx', mul_assoc, ← map_mul]⟩
  | add x y ihx ihy =>
    obtain ⟨x', hx'⟩ := ihx; obtain ⟨y', hy'⟩ := ihy
    exact ⟨x' + y', by rw [map_add, add_mul, hx', hy', ← mul_add, ← map_add]⟩

private lemma leftDegLe_mul_mem {M W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup W] [Module ℝ W] {d₁ d₂ : ℕ} {x y : ExteriorAlgebra ℝ (M × W)}
    (hx : x ∈ leftDegLe M W d₁) (hy : y ∈ leftDegLe M W d₂) :
    x * y ∈ leftDegLe M W (d₁ + d₂) := by
  let inl := ExteriorAlgebra.map (LinearMap.inl ℝ M W)
  let inr := ExteriorAlgebra.map (LinearMap.inr ℝ M W)
  let F := LinearMap.mul ℝ (ExteriorAlgebra ℝ (M × W))
  refine (show leftDegLe M W d₁ ≤ (leftDegLe M W (d₁ + d₂)).comap (F.flip y) from
    iSup_le fun _ ↦ Submodule.map₂_le.mpr fun _ ⟨α₁, hα₁, h1⟩ _ ⟨β₁, _, h2⟩ ↦ by
      rw [← h1, ← h2, Submodule.mem_comap, LinearMap.flip_apply]
      refine (show leftDegLe M W d₂ ≤ (leftDegLe M W (d₁ + d₂)).comap (F (inl α₁ * inr β₁)) from
        iSup_le fun _ ↦ Submodule.map₂_le.mpr fun _ ⟨α₂, hα₂, h3⟩ _ ⟨β₂, _, h4⟩ ↦ by
          rw [← h3, ← h4, Submodule.mem_comap]
          obtain ⟨β₁', hcomm⟩ := map_inr_mul_map_inl hα₂ β₁
          change (inl α₁ * inr β₁) * (inl α₂ * inr β₂) ∈ leftDegLe M W (d₁ + d₂)
          dsimp only [inl, inr]
          rw [mul_assoc (ExteriorAlgebra.map _ α₁), ← mul_assoc (ExteriorAlgebra.map _ β₁), hcomm,
            mul_assoc (ExteriorAlgebra.map _ α₂), ← mul_assoc (ExteriorAlgebra.map _ α₁),
            ← map_mul, ← map_mul]
          exact map_inl_mul_map_inr_mem_leftDegLe (by omega) (SetLike.mul_mem_graded hα₁ hα₂) _)
        hy) hx

private lemma prodFiberIntegral_eq_zero_of_mem_leftDegLe {M W κ : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup W] [Module ℝ W] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ ℝ M) {d : ℕ} (hd : d < Fintype.card κ) {x : ExteriorAlgebra ℝ (M × W)}
    (hx : x ∈ leftDegLe M W d) : ExteriorAlgebra.prodFiberIntegral b.topIntegral x = 0 :=
  LinearMap.mem_ker.mp ((show leftDegLe M W d ≤
      LinearMap.ker (ExteriorAlgebra.prodFiberIntegral b.topIntegral) from
    iSup_le fun k ↦ Submodule.map₂_le.mpr fun _ ⟨α, hα, h1⟩ _ ⟨β, _, h2⟩ ↦ by
      rw [← h1, ← h2, LinearMap.mem_ker, LinearMap.mul_apply', AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply]
      rw [ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr,
        b.topIntegral_eq_zero_of_mem_exteriorPower_lt hα
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) hd), zero_smul]) hx)

private def parGrassmannTerm {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W)
    (a : Fin p × Fin p) : ExteriorAlgebra ℝ (ParGrassmannSpace p × W) :=
  ExteriorAlgebra.map (LinearMap.inl ℝ (ParGrassmannSpace p) W)
      (ExteriorAlgebra.ι ℝ (Pi.single a 1, 0)) *
    (ExteriorAlgebra.map (LinearMap.inl ℝ (ParGrassmannSpace p) W)
        (∑ b : Fin p × Fin p, M a b • ExteriorAlgebra.ι ℝ (0, Pi.single b 1)) +
      ExteriorAlgebra.map (LinearMap.inr ℝ (ParGrassmannSpace p) W)
        (ExteriorAlgebra.ι ℝ (xPerp a)))

/-- Parallel quadratic Grassmann action with transverse linear shift `xPerp`
(`eq:psi-par-integral-computation`, `main.tex:811`). -/
def parGrassmannAction {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    ExteriorAlgebra ℝ (ParGrassmannSpace p × W) :=
  ∑ a : Fin p × Fin p, parGrassmannTerm M xPerp a

/-- Unfolding equality for `parGrassmannAction`. -/
theorem parGrassmannAction_def {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    parGrassmannAction M xPerp = ∑ a : Fin p × Fin p,
      ExteriorAlgebra.map (LinearMap.inl ℝ (ParGrassmannSpace p) W)
          (ExteriorAlgebra.ι ℝ (Pi.single a 1, 0)) *
        (ExteriorAlgebra.map (LinearMap.inl ℝ (ParGrassmannSpace p) W)
            (∑ b : Fin p × Fin p, M a b • ExteriorAlgebra.ι ℝ (0, Pi.single b 1)) +
          ExteriorAlgebra.map (LinearMap.inr ℝ (ParGrassmannSpace p) W)
            (ExteriorAlgebra.ι ℝ (xPerp a))) := by rfl

/-- Terminating Grassmann exponential `exp (parGrassmannAction M xPerp)` in degree `≤ p^2`. -/
def parGrassmannExp {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    ExteriorAlgebra ℝ (ParGrassmannSpace p × W) :=
  ∑ k ∈ Finset.range (p * p + 1), (k.factorial : ℝ)⁻¹ • (parGrassmannAction M xPerp) ^ k

/-- Unfolding equality for `parGrassmannExp`. -/
theorem parGrassmannExp_def {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    parGrassmannExp M xPerp = ∑ k ∈ Finset.range (p * p + 1),
      (k.factorial : ℝ)⁻¹ • (parGrassmannAction M xPerp) ^ k := by rfl

private lemma parGrassmannTerm_eq_ι_mul_ι {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W)
    (a : Fin p × Fin p) :
    parGrassmannTerm M xPerp a = ExteriorAlgebra.ι ℝ ((Pi.single a 1, 0), (0 : W)) *
      ExteriorAlgebra.ι ℝ (((0 : Fin p × Fin p → ℝ), fun b ↦ M a b), xPerp a) := by
  have hsum : (∑ b : Fin p × Fin p, M a b •
      ExteriorAlgebra.ι ℝ ((0 : Fin p × Fin p → ℝ), (Pi.single b 1 : Fin p × Fin p → ℝ))) =
      ExteriorAlgebra.ι ℝ ((0 : Fin p × Fin p → ℝ), fun b ↦ M a b) := by
    have hsm : ∀ b : Fin p × Fin p, M a b •
        ExteriorAlgebra.ι ℝ ((0 : Fin p × Fin p → ℝ), (Pi.single b 1 : Fin p × Fin p → ℝ)) =
        ExteriorAlgebra.ι ℝ
          (M a b • ((0 : Fin p × Fin p → ℝ), (Pi.single b 1 : Fin p × Fin p → ℝ))) :=
      fun _ ↦ (LinearMap.map_smul (ExteriorAlgebra.ι ℝ) _ _).symm
    simp_rw [hsm, ← map_sum]
    exact congrArg (ExteriorAlgebra.ι ℝ)
      (Prod.ext (by simp [Prod.fst_sum]) (by ext b; simp [Prod.snd_sum, Pi.single_apply]))
  rw [parGrassmannTerm, ExteriorAlgebra.map_apply_ι, hsum, ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.map_apply_ι, ← map_add]
  congr 1; exact congrArg (ExteriorAlgebra.ι ℝ) (Prod.ext (by simp) (by simp))

private lemma commute_ι_mul_ι {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (x y z w : E) : Commute (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y)
      (ExteriorAlgebra.ι R z * ExteriorAlgebra.ι R w) := by
  have h1 : ∀ u v a : E, (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) * ExteriorAlgebra.ι R a =
      ExteriorAlgebra.ι R a * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) := fun u v a ↦ by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) v a),
      mul_neg, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) u a),
      neg_mul, neg_neg, mul_assoc]
  rw [Commute, SemiconjBy, ← mul_assoc, h1 x y z, mul_assoc, h1 x y w, ← mul_assoc]

private lemma ι_mul_ι_sq_zero {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] (x y : E) :
    (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) *
      (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι R y),
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := R) y x), neg_mul, mul_neg]
  simp only [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero]

private lemma add_pow_succ_of_commute_sq_zero {A : Type*} [Ring A] {a b : A}
    (hcomm : Commute a b) (hasq : a * a = 0) :
    ∀ k : ℕ, (a + b) ^ (k + 1) = b ^ (k + 1) + (k + 1) • (a * b ^ k)
  | 0 => by simp [add_comm]
  | k + 1 => by
    have hkill : (k + 1) • (a * b ^ k) * a = 0 := by
      rw [smul_mul_assoc, mul_assoc a (b ^ k), ← (hcomm.pow_right k).eq, ← mul_assoc a a,
        hasq, zero_mul, smul_zero]
    rw [pow_succ, add_pow_succ_of_commute_sq_zero hcomm hasq k, add_mul, mul_add, mul_add,
      ← pow_succ, hcomm.symm.pow_left (k + 1), hkill, smul_mul_assoc, zero_add, mul_assoc,
      ← pow_succ, add_assoc, add_comm (a * b ^ (k + 1)), add_assoc, ← succ_nsmul]

private lemma sum_pow_succ_eq_zero_of_commute_sq_zero {A : Type*} [Ring A] :
    ∀ (l : List A), l.Pairwise Commute → (∀ x ∈ l, x * x = 0) → l.sum ^ (l.length + 1) = 0
  | [], _, _ => by simp
  | a :: t, hp, hsq => by
    obtain ⟨hat, hpt⟩ := List.pairwise_cons.mp hp
    have ih := sum_pow_succ_eq_zero_of_commute_sq_zero t hpt fun x hx ↦
      hsq x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, List.length_cons,
      add_pow_succ_of_commute_sq_zero (Commute.list_sum_right a t hat)
        (hsq a List.mem_cons_self) _,
      ih, show t.sum ^ (t.length + 2) = 0 by rw [pow_succ, ih, zero_mul],
      mul_zero, smul_zero, add_zero]

private lemma exp_list_sum_eq_prod_one_add {A : Type*} [Ring A] [Algebra ℝ A] :
    ∀ (l : List A), l.Pairwise Commute → (∀ x ∈ l, x * x = 0) →
      (∑ k ∈ Finset.range (l.length + 1), (k.factorial : ℝ)⁻¹ • l.sum ^ k) =
        (l.map (1 + ·)).prod
  | [], _, _ => by simp
  | a :: t, hp, hsq => by
    obtain ⟨hat, hpt⟩ := List.pairwise_cons.mp hp
    have hsqt : ∀ x ∈ t, x * x = 0 := fun x hx ↦ hsq x (List.mem_cons_of_mem _ hx)
    have ih := exp_list_sum_eq_prod_one_add t hpt hsqt
    rw [List.sum_cons, List.length_cons, List.map_cons, List.prod_cons, ← ih,
      Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    simp_rw [add_pow_succ_of_commute_sq_zero (Commute.list_sum_right a t hat)
      (hsq a List.mem_cons_self), smul_add, Finset.sum_add_distrib]
    have hs1 : (∑ k ∈ Finset.range (t.length + 1), ((k + 1).factorial : ℝ)⁻¹ • t.sum ^ (k + 1)) +
        1 = ∑ k ∈ Finset.range (t.length + 1), (k.factorial : ℝ)⁻¹ • t.sum ^ k := by
      rw [show (1 : A) = (Nat.factorial 0 : ℝ)⁻¹ • t.sum ^ 0 by simp,
        ← Finset.sum_range_succ' (fun k ↦ (k.factorial : ℝ)⁻¹ • t.sum ^ k), Finset.sum_range_succ,
        sum_pow_succ_eq_zero_of_commute_sq_zero t hpt hsqt, smul_zero, add_zero]
    have hs2 : ∑ k ∈ Finset.range (t.length + 1),
        ((k + 1).factorial : ℝ)⁻¹ • ((k + 1) • (a * t.sum ^ k)) =
        a * ∑ k ∈ Finset.range (t.length + 1), (k.factorial : ℝ)⁻¹ • t.sum ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul, ← mul_smul_comm]
    rw [add_right_comm, hs1, hs2, one_add_mul]

private lemma parGrassmannExp_eq_prod {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    parGrassmannExp M xPerp = ((List.finRange (p * p)).map fun k ↦
      1 + parGrassmannTerm M xPerp (finProdFinEquiv.symm k)).prod := by
  let l := (List.finRange (p * p)).map fun k ↦ parGrassmannTerm M xPerp (finProdFinEquiv.symm k)
  have hl_sum : l.sum = parGrassmannAction M xPerp := by
    rw [parGrassmannAction, Fintype.sum_equiv finProdFinEquiv _
      (fun k ↦ parGrassmannTerm M xPerp (finProdFinEquiv.symm k)) (fun _ ↦ by simp),
      Fin.sum_univ_def]
  have hl_comm : l.Pairwise Commute := List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by
    simp only [l, List.getElem_map, parGrassmannTerm_eq_ι_mul_ι]; exact commute_ι_mul_ι _ _ _ _
  have hl_sq : ∀ x ∈ l, x * x = 0 := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [parGrassmannTerm_eq_ι_mul_ι]; exact ι_mul_ι_sq_zero _ _
  have hexp := exp_list_sum_eq_prod_one_add l hl_comm hl_sq
  rw [show l.length = p * p by simp [l], hl_sum] at hexp
  rw [parGrassmannExp_def, hexp, List.map_map]; rfl

private lemma prod_one_add_sub_map_inl_mem_leftDegLe {M W : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup W] [Module ℝ W] :
    ∀ l : List (ExteriorAlgebra ℝ M × ExteriorAlgebra ℝ (M × W)),
      (∀ ac ∈ l, ac.1 ∈ ⋀[ℝ]^2 M ∧ ac.2 ∈ leftDegLe M W 1) →
      (l.map fun ac ↦ 1 + ExteriorAlgebra.map (LinearMap.inl ℝ M W) ac.1 + ac.2).prod ∈
          leftDegLe M W (2 * l.length) ∧
        (l.map fun ac ↦ 1 + ExteriorAlgebra.map (LinearMap.inl ℝ M W) ac.1 + ac.2).prod -
          ExteriorAlgebra.map (LinearMap.inl ℝ M W) (l.map Prod.fst).prod ∈
          leftDegLe M W (2 * l.length - 1)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, map_one, sub_self, Submodule.zero_mem,
      List.length_nil, mul_zero, and_true]
    simpa using map_inl_mul_map_inr_mem_leftDegLe (le_refl 0)
      (SetLike.one_mem_graded (A := fun i ↦ ⋀[ℝ]^i M)) (1 : ExteriorAlgebra ℝ W)
  | ⟨a, c⟩ :: t, hl => by
    obtain ⟨ha, hc⟩ := hl ⟨a, c⟩ List.mem_cons_self
    obtain ⟨hP, hdiff⟩ := prod_one_add_sub_map_inl_mem_leftDegLe t fun ac h ↦
      hl ac (List.mem_cons_of_mem _ h)
    let inl := ExteriorAlgebra.map (LinearMap.inl ℝ M W)
    have h1mem : (1 : ExteriorAlgebra ℝ (M × W)) ∈ leftDegLe M W 2 := by
      simpa using map_inl_mul_map_inr_mem_leftDegLe (by omega)
        (SetLike.one_mem_graded (A := fun i ↦ ⋀[ℝ]^i M)) (1 : ExteriorAlgebra ℝ W)
    have ha2 : inl a ∈ leftDegLe M W 2 := by
      simpa [inl] using map_inl_mul_map_inr_mem_leftDegLe (le_refl 2) ha (1 : ExteriorAlgebra ℝ W)
    have hfac : 1 + inl a + c ∈ leftDegLe M W 2 :=
      Submodule.add_mem _ (Submodule.add_mem _ h1mem ha2) (leftDegLe_mono (by omega) hc)
    refine ⟨?_, ?_⟩
    · rw [show 2 * ((⟨a, c⟩ :: t).length) = 2 + 2 * t.length by simp; omega]
      exact leftDegLe_mul_mem hfac hP
    · simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons]
      rw [show (1 + inl a + c) * (t.map fun ac ↦ 1 + inl ac.1 + ac.2).prod -
          inl a * inl (t.map Prod.fst).prod = (t.map fun ac ↦ 1 + inl ac.1 + ac.2).prod +
            (inl a * ((t.map fun ac ↦ 1 + inl ac.1 + ac.2).prod - inl (t.map Prod.fst).prod) +
              c * (t.map fun ac ↦ 1 + inl ac.1 + ac.2).prod) by noncomm_ring]
      refine Submodule.add_mem _ (leftDegLe_mono (by omega) hP) (Submodule.add_mem _ ?_
        (leftDegLe_mono (by omega) (leftDegLe_mul_mem hc hP)))
      cases t with | nil => simp | cons d s =>
        exact leftDegLe_mono (by simp; omega) (leftDegLe_mul_mem ha2 hdiff)

/-- Künneth Berezin integral with transverse shift `xPerp` and transverse integrand `β`
(`eq:psi-par-integral-computation`, `eq:psi-par-integrated`, `main.tex:811-894`). -/
theorem prodFiberIntegral_parGrassmannExp_mul {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W)
    (β : ExteriorAlgebra ℝ W) :
    ExteriorAlgebra.prodFiberIntegral (parGrassmannBasis p).topIntegral
        (parGrassmannExp M xPerp * ExteriorAlgebra.map (LinearMap.inr ℝ _ _) β) = M.det • β := by
  let inl := ExteriorAlgebra.map (LinearMap.inl ℝ (ParGrassmannSpace p) W)
  let inr := ExteriorAlgebra.map (LinearMap.inr ℝ (ParGrassmannSpace p) W)
  let A_l : Fin p × Fin p → ExteriorAlgebra ℝ (ParGrassmannSpace p) := fun a ↦
    ExteriorAlgebra.ι ℝ (Pi.single a 1, 0) * ∑ b, M a b • ExteriorAlgebra.ι ℝ (0, Pi.single b 1)
  have hA_deg : ∀ a, A_l a ∈ ⋀[ℝ]^2 (ParGrassmannSpace p) := fun a ↦
    SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
      (Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _))
  let lA := (List.finRange (p * p)).map fun k ↦ A_l (finProdFinEquiv.symm k)
  let pairs := (List.finRange (p * p)).map fun k ↦
    (A_l (finProdFinEquiv.symm k),
      inl (ExteriorAlgebra.ι ℝ (Pi.single (finProdFinEquiv.symm k) 1, 0)) *
        inr (ExteriorAlgebra.ι ℝ (xPerp (finProdFinEquiv.symm k))))
  have hvan : ExteriorAlgebra.prodFiberIntegral (parGrassmannBasis p).topIntegral
      ((parGrassmannExp M xPerp - inl lA.prod) * inr β) = 0 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [parGrassmannExp_eq_prod]; simp [lA, inl]
    · have hpairs := prod_one_add_sub_map_inl_mem_leftDegLe pairs fun ac h ↦ by
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
        exact ⟨hA_deg _, map_inl_mul_map_inr_mem_leftDegLe (le_refl 1)
          (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _) _⟩
      have h1 : (pairs.map fun ac ↦ 1 + inl ac.1 + ac.2).prod = parGrassmannExp M xPerp := by
        rw [parGrassmannExp_eq_prod]; dsimp only [pairs]; rw [List.map_map]
        exact congrArg List.prod (List.map_congr_left fun k _ ↦ by
          simp [parGrassmannTerm, A_l, inl, inr, mul_add, add_assoc])
      have hdiff : parGrassmannExp M xPerp - inl lA.prod ∈
          leftDegLe (ParGrassmannSpace p) W (2 * (p * p) - 1) := by
        rw [← h1, show lA = pairs.map Prod.fst by dsimp only [pairs, lA]; rw [List.map_map]; rfl]
        simpa [pairs] using hpairs.2
      have hpp := Nat.mul_pos hp hp
      refine prodFiberIntegral_eq_zero_of_mem_leftDegLe (parGrassmannBasis p) ?_
        (leftDegLe_mul_mem hdiff (by
          simpa [inr] using map_inl_mul_map_inr_mem_leftDegLe (le_refl 0)
            (SetLike.one_mem_graded (A := fun i ↦ ⋀[ℝ]^i (ParGrassmannSpace p))) β))
      rw [Fintype.card_fin]; omega
  rw [sub_mul, map_sub, sub_eq_zero] at hvan
  rw [hvan, ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr]; congr 1
  let gM : ParGrassmannSpace p →ₗ[ℝ] ParGrassmannSpace p :=
    LinearMap.prodMap LinearMap.id (Matrix.toLin' Mᵀ)
  have hlA_map : lA.prod =
      ExteriorAlgebra.map gM ((parGrassmannBasis p).ExteriorAlgebra Finset.univ) := by
    rw [parGrassmannBasis_exteriorAlgebra_univ, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k _ ↦ ?_)
    simp only [Function.comp_apply, map_mul, ExteriorAlgebra.map_apply_ι, A_l]; congr 1
    · congr 1; simp [gM]
    · have hvec : gM ((0 : Fin p × Fin p → ℝ), Pi.single (finProdFinEquiv.symm k) (1 : ℝ)) =
          ((0 : Fin p × Fin p → ℝ), fun b ↦ M (finProdFinEquiv.symm k) b) := by
        ext b <;> simp [gM, Matrix.toLin'_apply]
      have hsum : ((0 : Fin p × Fin p → ℝ), fun b ↦ M (finProdFinEquiv.symm k) b) =
          ∑ b, M (finProdFinEquiv.symm k) b • ((0 : Fin p × Fin p → ℝ), Pi.single b (1 : ℝ)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by ext b; simp [Prod.snd_sum, Pi.single_apply])
      rw [hvec, hsum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul]
  let bProd := (Pi.basisFun ℝ (Fin p × Fin p)).prod (Pi.basisFun ℝ (Fin p × Fin p))
  have hdet_gM : LinearMap.det gM = M.det := by
    rw [← LinearMap.det_toMatrix bProd]
    have hmat : LinearMap.toMatrix bProd bProd gM = Matrix.fromBlocks 1 0 0 Mᵀ := by
      ext x y; rcases x with i | i <;> rcases y with j | j <;>
        simp [bProd, gM, LinearMap.toMatrix_apply, Matrix.one_apply, Matrix.toLin'_apply,
          Pi.single_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_transpose]
  rw [hlA_map, (parGrassmannBasis p).topIntegral_map,
    (parGrassmannBasis p).topIntegral_basis_univ, mul_one, hdet_gM]

/-- Parallel Berezin integral with transverse shift `xPerp`
(`eq:psi-par-integral-computation`). -/
def berezinParWithShift {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) : ℝ :=
  ExteriorAlgebra.algebraMapInv
    (ExteriorAlgebra.prodFiberIntegral (parGrassmannBasis p).topIntegral
      (parGrassmannExp M xPerp))

/-- Unfolding equality for `berezinParWithShift`. -/
theorem berezinParWithShift_def {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    berezinParWithShift M xPerp = ExteriorAlgebra.algebraMapInv
      (ExteriorAlgebra.prodFiberIntegral (parGrassmannBasis p).topIntegral
        (parGrassmannExp M xPerp)) := by rfl

/-- Exact evaluation `berezinParWithShift M xPerp = M.det` (independent of `xPerp`). -/
theorem berezinParWithShift_eq_det {W : Type*} [AddCommGroup W] [Module ℝ W] {p : ℕ}
    (M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (xPerp : Fin p × Fin p → W) :
    berezinParWithShift M xPerp = M.det := by
  have h1 : parGrassmannExp M xPerp = parGrassmannExp M xPerp *
      ExteriorAlgebra.map (LinearMap.inr ℝ _ _) (1 : ExteriorAlgebra ℝ W) := by simp
  rw [berezinParWithShift_def, h1, prodFiberIntegral_parGrassmannExp_mul, map_smul, map_one,
    smul_eq_mul, mul_one]

/-- Integrated parallel fermion factor (`eq:psi-par-integrated`, `main.tex:894`). -/
theorem inv_gramDet_mul_berezinParWithShift {N p : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hp : 1 ≤ p) {νSq : ℝ} (hν : 0 < νSq) {v : Fin p → EuclideanSpace ℝ (Fin N)}
    (hgram : gramMatrix v = νSq • 1) {Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    (hG : ∀ i j i' j' : Fin p, j ≤ i → Gtilde (i, j) (i', j') = 0)
    (xPerp : Fin p × Fin p → W) :
    (|(gramMatrix v).det| ^ p)⁻¹ * berezinParWithShift (parMtilde νSq Gtilde) xPerp =
      -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) *
        (Matrix.of fun I J : UpperPair p ↦ Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)).det := by
  have hdet_g : |(gramMatrix v).det| ^ p = νSq ^ (p ^ 2) := by
    rw [hgram, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      abs_of_pos (pow_pos hν p), ← pow_mul, sq]
  rw [hdet_g, berezinParWithShift_eq_det, det_parMtilde hp νSq hG]
  have hne : νSq ^ (p ^ 2) ≠ 0 := pow_ne_zero _ hν.ne'; field_simp [hne]

/-- Specialization of `inv_gramDet_mul_berezinParWithShift` to `tildeG G v` giving `fpDet G v`. -/
theorem inv_gramDet_mul_berezinParWithShift_tildeG {N p : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] (hp : 1 ≤ p) {νSq : ℝ} (hν : 0 < νSq)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    {v : Fin p → EuclideanSpace ℝ (Fin N)} (hgram : gramMatrix v = νSq • 1)
    (xPerp : Fin p × Fin p → W) :
    (|(gramMatrix v).det| ^ p)⁻¹ *
        berezinParWithShift (parMtilde νSq (Matrix.of fun a b ↦ tildeG G v a.1 a.2 b.1 b.2))
          xPerp = -((p : ℝ) - 2) * (2 : ℝ) ^ (p - 1) * fpDet G v := by
  rw [inv_gramDet_mul_berezinParWithShift hp hν hgram (fun _ _ _ _ h ↦ tildeG_of_le G v h _ _),
    fpDet_def]; congr 2; ext I J; simp [fpMatrix_apply]

/-! ### Parallel Super-Determinant, Erratum 3, and Intended-Domain Witness -/

/-- Parallel super-determinant (`sec:nft`, `eq:intpsiparafinal`, `main.tex:1554`, Erratum 3):
`(νSq ^ (p ^ 2))⁻¹ * |(parMtilde νSq Gtilde).det| = 2 ^ (p - 1) * (p - 2) * |Δ|`. -/
theorem abs_det_parMtilde_div_gram {p : ℕ} (hp : 3 ≤ p) {νSq : ℝ} (hν : 0 < νSq)
    {Gtilde : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    (hG : ∀ i j i' j' : Fin p, j ≤ i → Gtilde (i, j) (i', j') = 0) :
    (νSq ^ (p ^ 2))⁻¹ * |(parMtilde νSq Gtilde).det| = (2 : ℝ) ^ (p - 1) * ((p : ℝ) - 2) *
      |(Matrix.of fun I J : UpperPair p ↦ Gtilde I.1 J.1 - Gtilde I.1 (J.1.2, J.1.1)).det| := by
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [det_parMtilde (by omega) νSq hG, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos hp2, abs_of_pos (pow_pos two_pos _), abs_of_pos (pow_pos hν _)]
  have hne : νSq ^ (p ^ 2) ≠ 0 := pow_ne_zero _ hν.ne'; field_simp [hne]

/-- Specialization of `abs_det_parMtilde_div_gram` to `tildeG G v` recovering `|fpDet G v|`. -/
theorem abs_det_parMtilde_div_gram_tildeG {N p : ℕ} (hp : 3 ≤ p) {νSq : ℝ} (hν : 0 < νSq)
    (G : (Fin p → EuclideanSpace ℝ (Fin N)) → Fin p → Fin p → ℝ)
    (v : Fin p → EuclideanSpace ℝ (Fin N)) :
    (νSq ^ (p ^ 2))⁻¹ *
        |(parMtilde νSq (Matrix.of fun a b ↦ tildeG G v a.1 a.2 b.1 b.2)).det| =
      (2 : ℝ) ^ (p - 1) * ((p : ℝ) - 2) * |fpDet G v| := by
  rw [abs_det_parMtilde_div_gram hp hν (fun _ _ _ _ h ↦ tildeG_of_le G v h _ _), fpDet_def]
  congr 3; ext I J; simp [fpMatrix_apply]

/-- **Erratum 3 counterexample** (`arXiv:2510.20398v1`, `main.tex:1554`, `eq:intpsiparafinal`):
on `stdFrame3` with `β = 1`, `Δ = -1 < 0`, so `2^(p-1)(p-2)|Δ| = 4 ≠ -4`. -/
theorem erratum3_intpsiparafinal_counterexample :
    IsStrictTriangularGauge (le_refl 3) stdFrame3 ∧
      gaugeResidual detTensor3 (linearGauge (le_refl 3) 1) stdFrame3 = 0 ∧
      fpDet (linearGauge (le_refl 3) 1) stdFrame3 = -1 ∧
      ((1 : ℝ) ^ (3 ^ 2))⁻¹ * |(parMtilde (p := 3) 1 (Matrix.of fun a b ↦
        tildeG (linearGauge (le_refl 3) 1) stdFrame3 a.1 a.2 b.1 b.2)).det| = 4 ∧
      (2 : ℝ) ^ (3 - 1) * ((3 : ℝ) - 2) * |fpDet (linearGauge (le_refl 3) 1) stdFrame3| = 4 ∧
      (2 : ℝ) ^ (3 - 1) * ((3 : ℝ) - 2) * fpDet (linearGauge (le_refl 3) 1) stdFrame3 = -4 := by
  obtain ⟨hstrict, _, hgauge, hfp⟩ := stdFrame3_strictTriangularGauge_and_fpDet 1
  have hfp_val : fpDet (linearGauge (le_refl 3) 1) stdFrame3 = -1 := by rw [hfp]; norm_num
  have hsuper : ((1 : ℝ) ^ (3 ^ 2))⁻¹ * |(parMtilde (p := 3) 1 (Matrix.of fun a b ↦
      tildeG (linearGauge (le_refl 3) 1) stdFrame3 a.1 a.2 b.1 b.2)).det| = 4 := by
    rw [abs_det_parMtilde_div_gram_tildeG (le_refl 3) one_pos, hfp_val]; norm_num
  refine ⟨hstrict, hgauge, hfp_val, hsuper, ?_, ?_⟩ <;> (rw [hfp_val]; norm_num)

/-- Intended-domain non-vacuity witness on `stdFrame3` for `detTensor3` and `linearGauge`. -/
theorem stdFrame3_parallelTransverse_witness {W : Type*} [AddCommGroup W] [Module ℝ W]
    (β : ℝ) (xPerp : Fin 3 × Fin 3 → W) :
    gramMatrix stdFrame3 = (1 : ℝ) • 1 ∧ (gramMatrix stdFrame3).PosDef ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (parProjector stdFrame3) = 3 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (perpProjector stdFrame3) = 0 ∧
      (|(gramMatrix stdFrame3).det| ^ 3)⁻¹ *
          berezinParWithShift (parMtilde (p := 3) 1 (Matrix.of fun a b ↦
            tildeG (linearGauge (le_refl 3) β) stdFrame3 a.1 a.2 b.1 b.2)) xPerp =
        -4 * (-β) ^ 3 := by
  have horth_set := detTensor3_unitEigenpair_and_injectiveNorm.2.1
  have horth := orthonormal_iff_ite.mp (unitEigenpair_orthonormal horth_set one_ne_zero)
  have hgram : gramMatrix stdFrame3 = (1 : ℝ) • 1 := by
    ext i j
    rw [gramMatrix_apply, horth i j, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_mul]
  have hli := (unitEigenpair_orthonormal horth_set one_ne_zero).linearIndependent
  have hber : (|(gramMatrix stdFrame3).det| ^ 3)⁻¹ *
      berezinParWithShift (parMtilde (p := 3) 1 (Matrix.of fun a b ↦
        tildeG (linearGauge (le_refl 3) β) stdFrame3 a.1 a.2 b.1 b.2)) xPerp = -4 * (-β) ^ 3 := by
    rw [inv_gramDet_mul_berezinParWithShift_tildeG (by omega) one_pos _ hgram,
      (stdFrame3_strictTriangularGauge_and_fpDet β).2.2.2]; norm_num
  exact ⟨hgram, gramMatrix_posDef_of_linearIndependent hli, by simpa using trace_parProjector hli,
    by simpa using trace_perpProjector hli (le_refl 3), hber⟩

end Papers.arxiv_2510_20398
