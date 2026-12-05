module

/- Source paper attribution (adapted work):
Title: Eigenvalue bounds for the quantum chromatic number of graph powers
Authors: Aida Abiad, Benjamin Jany
Source: arXiv:2503.02367 (v1), https://arxiv.org/abs/2503.02367
Copyright: Copyright (c) 2025 Aida Abiad, Benjamin Jany
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2503_02367.FirstInertialBound
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

/-!
# Tracial, Quantum, and Classical First Inertial-Type Bounds

This module formalizes Corollary 11, Theorem 10, and Theorem 2 of
`arXiv:2503.02367v1` (Abiad and Jany):

1. **Tracial and infinite-dimensional first inertial bound (Corollary 11)**:
   for any concrete von Neumann algebra $M \subseteq \mathcal{B}(H)$ with a tracial state $\tau$
   and any $c$-outcome projection-valued distance-$k$ coloring $\{P_{v,s} : v \in V, s \in [c]\}
   \subset \mathcal{P}(M)$,
   $$|V| / \min\{|\{i : w(p) \le p(\lambda_i)\}|,\, |\{i : p(\lambda_i) \le W(p)\}|\} \le c,$$
   proved on $\ell^2(V; H)$ via polar decomposition of $\Pi_+ Q$ and the double commutant theorem
   $M'' = M$.
2. **Finite-dimensional quantum and classical first inertial bounds (Theorems 10 and 2)**:
   specializing Corollary 11 to $M_d(\mathbb{C})$ with the normalized matrix trace gives Theorem 10
   for $\chi_{kq}(G)$, Theorem 2 for $\chi_k(G) = \chi(G^k)$, and the $k = 1$ specialization
   (`[acf2019, Theorem 3.1]`).
3. **Sharpness and joint non-vacuity witnesses on `cycleGraph 6`**:
   evaluation for $p = X$ ($6 / 3 = 2 = \chi_q(C_6)$) and exact attainment at $k = 2$ for
   $p(x) = x^2 - 2$ ($6 / 2 = 3 = \chi_{2q}(C_6) = \chi((C_6)^2)$).

## Main declarations

- **Tracial / infinite-dimensional first inertial bound**:
  `Papers.arxiv_2503_02367.firstInertial_le_tracialQuantumDistChromaticNumber`.
- **Quantum and classical first inertial bounds**:
  `Papers.arxiv_2503_02367.firstInertial_le_quantumDistChromaticNumber`,
  `Papers.arxiv_2503_02367.firstInertial_le_distChromaticNumber`,
  `Papers.arxiv_2503_02367.firstInertial_k_one_le_quantumChromaticNumber`,
  `Papers.arxiv_2503_02367.firstInertial_k_one_le_chromaticNumber`.
- **Sharpness and non-vacuity witnesses**:
  `Papers.arxiv_2503_02367.firstInertial_witness_cycleGraph_six_X`,
  `Papers.arxiv_2503_02367.firstInertial_sharp_cycleGraph_six_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02367v1`):
- Section 2, Theorem 2 (`\label{thm:1st_inertial_chi}`, L370–375):
  `Papers.arxiv_2503_02367.firstInertial_le_distChromaticNumber`.
- Section 4.1, Theorem 10 (`\label{thmquantum:1st_inertial_chi}`, L509–518):
  `Papers.arxiv_2503_02367.firstInertial_le_quantumDistChromaticNumber`.
- Section 4.1, $k = 1$ corollary (`[acf2019, Theorem 3.1]`, L521):
  `Papers.arxiv_2503_02367.firstInertial_k_one_le_quantumChromaticNumber` and
  `Papers.arxiv_2503_02367.firstInertial_k_one_le_chromaticNumber`.
- Section 4.1, Corollary 11 (`\label{coro:firstinertialinifinitedimprojectors}`, L527–529):
  `Papers.arxiv_2503_02367.firstInertial_le_tracialQuantumDistChromaticNumber`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Finset InnerProductSpace Matrix MatrixOrder Polynomial
open TauCeti

namespace Papers.arxiv_2503_02367

/-! ### 1. Block-Operator Calculus on $\ell^2(V; H)$ and Tracial Corollary 11 -/

section TracialFirstInertial

variable {V H : Type*} [Fintype V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def coordOut (u : V) : PiLp 2 (fun _ : V ↦ H) →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact PiLp.norm_apply_le x u)

omit [CompleteSpace H] in
private lemma coordOut_apply (u : V) (x : PiLp 2 (fun _ : V ↦ H)) : coordOut u x = x u := rfl

private noncomputable def coordIn [DecidableEq V] (v : V) :
    H →L[ℂ] PiLp 2 (fun _ : V ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ WithLp.toLp 2 (Pi.single v ξ)
      map_add' := fun ξ η ↦ by ext u; by_cases h : u = v <;> simp [h]
      map_smul' := fun c ξ ↦ by ext u; by_cases h : u = v <;> simp [h] }
    1 (fun ξ ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (Pi.single v ξ : V → H)‖ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ x : V, ‖(Pi.single v ξ : V → H) x‖ ^ 2 = if x = v then ‖ξ‖ ^ 2 else 0 :=
          fun x ↦ by by_cases hx : x = v <;> simp [hx]
        simp [hterm]
      change ‖WithLp.toLp 2 (Pi.single v ξ : V → H)‖ ≤ ‖ξ‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single v ξ : V → H)), norm_nonneg ξ])

omit [CompleteSpace H] in
private lemma coordIn_apply [DecidableEq V] (v : V) (ξ : H) (u : V) :
    coordIn v ξ u = if u = v then ξ else 0 := by
  change (Pi.single v ξ : V → H) u = _
  by_cases h : u = v <;> simp [h]

omit [CompleteSpace H] in
private lemma sum_coordIn_comp_coordOut [DecidableEq V] :
    (∑ v : V, coordIn v ∘L coordOut v :
      PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) = 1 := by
  ext x u; simp [coordIn_apply, coordOut_apply]

omit [CompleteSpace H] in
private lemma inner_coordIn_left [DecidableEq V] (v : V) (ξ : H) (y : PiLp 2 (fun _ : V ↦ H)) :
    ⟪coordIn v ξ, y⟫_ℂ = ⟪ξ, coordOut v y⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ u : V, ⟪coordIn v ξ u, y u⟫_ℂ = if u = v then ⟪ξ, y v⟫_ℂ else 0 := fun u ↦ by
    rw [coordIn_apply]; by_cases h : u = v
    · subst h; simp
    · simp [h]
  simp [hterm, coordOut_apply]

omit [CompleteSpace H] in
private lemma inner_coordIn_right [DecidableEq V] (u : V) (x : PiLp 2 (fun _ : V ↦ H)) (η : H) :
    ⟪x, coordIn u η⟫_ℂ = ⟪coordOut u x, η⟫_ℂ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ v : V, ⟪x v, coordIn u η v⟫_ℂ = if v = u then ⟪x u, η⟫_ℂ else 0 := fun v ↦ by
    rw [coordIn_apply]; by_cases h : v = u
    · subst h; simp
    · simp [h]
  simp [hterm, coordOut_apply]

private noncomputable def blockEntry [DecidableEq V]
    (X : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) (u v : V) : H →L[ℂ] H :=
  coordOut u ∘L X ∘L coordIn v

omit [CompleteSpace H] in
private lemma blockEntry_apply [DecidableEq V]
    (X : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) (u v : V) (ξ : H) :
    blockEntry X u v ξ = X (coordIn v ξ) u := rfl

omit [CompleteSpace H] in
private lemma blockEntry_comp [DecidableEq V]
    (X Y : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) (u w : V) :
    blockEntry (X ∘L Y) u w = ∑ v : V, blockEntry X u v ∘L blockEntry Y v w := by
  apply ContinuousLinearMap.ext; intro ξ
  have hid : ∑ v : V, coordIn v (coordOut v (Y (coordIn w ξ))) = Y (coordIn w ξ) := by
    have h1 : (∑ v : V, coordIn v ∘L coordOut v) (Y (coordIn w ξ)) = Y (coordIn w ξ) := by
      rw [sum_coordIn_comp_coordOut]; rfl
    rw [sum_apply] at h1; exact h1
  calc blockEntry (X ∘L Y) u w ξ
      = (X (Y (coordIn w ξ))) u := rfl
    _ = (X (∑ v : V, coordIn v (coordOut v (Y (coordIn w ξ))))) u := by rw [hid]
    _ = (∑ v : V, X (coordIn v (coordOut v (Y (coordIn w ξ))))) u := by rw [map_sum]
    _ = ∑ v : V, (blockEntry X u v ∘L blockEntry Y v w) ξ := by
          have hsum : ∀ (S : Finset V) (f : V → PiLp 2 (fun _ : V ↦ H)),
              (∑ v ∈ S, f v) u = ∑ v ∈ S, f v u := fun S f ↦ by
            induction S using Finset.induction_on with
            | empty => rfl
            | insert a S ha ih => simp [Finset.sum_insert ha, ih]
          exact hsum Finset.univ _
    _ = (∑ v : V, blockEntry X u v ∘L blockEntry Y v w) ξ := by rw [sum_apply]

private lemma blockEntry_adjoint [DecidableEq V]
    (X : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) (u v : V) :
    blockEntry (ContinuousLinearMap.adjoint X) u v =
      ContinuousLinearMap.adjoint (blockEntry X v u) := by
  apply ContinuousLinearMap.ext; intro ξ
  apply ext_inner_right ℂ; intro η
  calc ⟪blockEntry (ContinuousLinearMap.adjoint X) u v ξ, η⟫_ℂ
      = ⟪(ContinuousLinearMap.adjoint X) (coordIn v ξ), coordIn u η⟫_ℂ :=
        (inner_coordIn_right u _ η).symm
    _ = ⟪coordIn v ξ, X (coordIn u η)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left X _ _
    _ = ⟪ξ, blockEntry X v u η⟫_ℂ := inner_coordIn_left v ξ _
    _ = ⟪ContinuousLinearMap.adjoint (blockEntry X v u) ξ, η⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left (blockEntry X v u) η ξ).symm

private lemma blockEntry_le_of_le [DecidableEq V]
    {X Y : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)} (hXY : X ≤ Y) (u : V) :
    blockEntry X u u ≤ blockEntry Y u u := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at hXY ⊢
  refine ⟨?_, fun ξ ↦ ?_⟩
  · intro η ζ
    have hsub : blockEntry Y u u - blockEntry X u u = blockEntry (Y - X) u u := by
      ext z; simp [blockEntry_apply]
    rw [hsub, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left,
      ← blockEntry_adjoint, hXY.isSelfAdjoint.adjoint_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hsub : (blockEntry Y u u - blockEntry X u u) ξ =
        coordOut u ((Y - X) (coordIn u ξ)) := rfl
    rw [hsub, ← inner_coordIn_right]
    exact (Complex.nonneg_iff.mp (hXY.inner_nonneg_left (coordIn u ξ))).1

private noncomputable def blockOp (T : V → V → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun u : V ↦ ∑ v : V, T u v (x v)
      map_add' := fun x y ↦ by ext u; simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext u; simp [Finset.smul_sum] }
    (∑ u : V, ∑ v : V, ‖T u v‖)
    (fun x ↦ by
      have hcoord : ∀ u : V, ‖∑ v : V, T u v (x v)‖ ≤ (∑ v : V, ‖T u v‖) * ‖x‖ := fun u ↦ by
        calc ‖∑ v : V, T u v (x v)‖
            ≤ ∑ v : V, ‖T u v (x v)‖ := norm_sum_le _ _
          _ ≤ ∑ v : V, ‖T u v‖ * ‖x‖ :=
              Finset.sum_le_sum fun v _ ↦ (T u v).le_opNorm (x v) |>.trans
                (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x v) (norm_nonneg _))
          _ = (∑ v : V, ‖T u v‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      have hsq : ‖WithLp.toLp 2 (fun u : V ↦ ∑ v : V, T u v (x.ofLp v))‖ ^ 2 ≤
          ((∑ u : V, ∑ v : V, ‖T u v‖) * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ u : V, ‖∑ v : V, T u v (x.ofLp v)‖ ^ 2
            ≤ ∑ u : V, ((∑ v : V, ‖T u v‖) * ‖x‖) ^ 2 :=
              Finset.sum_le_sum fun u _ ↦ sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                exact hcoord u)
          _ = (∑ u : V, (∑ v : V, ‖T u v‖) ^ 2) * ‖x‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.sum_mul]
          _ ≤ (∑ u : V, ∑ v : V, ‖T u v‖) ^ 2 * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_sq_le_sq_sum_of_nonneg fun u _ ↦
                  Finset.sum_nonneg fun v _ ↦ norm_nonneg _)
                (sq_nonneg _)
          _ = ((∑ u : V, ∑ v : V, ‖T u v‖) * ‖x‖) ^ 2 := by ring
      change ‖WithLp.toLp 2 (fun u : V ↦ ∑ v : V, T u v (x.ofLp v))‖ ≤
        (∑ u : V, ∑ v : V, ‖T u v‖) * ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun u : V ↦ ∑ v : V, T u v (x.ofLp v))),
        show 0 ≤ (∑ u : V, ∑ v : V, ‖T u v‖) * ‖x‖ by positivity])

omit [CompleteSpace H] in
private lemma blockOp_apply (T : V → V → (H →L[ℂ] H))
    (x : PiLp 2 (fun _ : V ↦ H)) (u : V) : blockOp T x u = ∑ v : V, T u v (x v) := rfl

omit [CompleteSpace H] in
private lemma blockEntry_blockOp [DecidableEq V] (T : V → V → (H →L[ℂ] H)) (u v : V) :
    blockEntry (blockOp T) u v = T u v := by
  ext ξ; rw [blockEntry_apply, blockOp_apply]
  have hterm : ∀ w : V, T u w (coordIn v ξ w) = if w = v then T u v ξ else 0 := fun w ↦ by
    rw [coordIn_apply]; by_cases h : w = v
    · subst h; simp
    · simp [h]
  simp [hterm]

omit [CompleteSpace H] in
private lemma blockOp_blockEntry [DecidableEq V]
    (X : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) :
    blockOp (blockEntry X) = X := by
  ext x u; rw [blockOp_apply]
  have hx : (∑ v : V, coordIn v (x v)) = x := by ext w; simp [coordIn_apply]
  calc ∑ v : V, blockEntry X u v (x v)
      = (∑ v : V, X (coordIn v (x v))) u := by simp [blockEntry_apply]
    _ = X (∑ v : V, coordIn v (x v)) u := by rw [map_sum]
    _ = X x u := by rw [hx]

omit [CompleteSpace H] in
private lemma blockOp_comp (S T : V → V → (H →L[ℂ] H)) :
    blockOp S ∘L blockOp T = blockOp (fun u w ↦ ∑ v : V, S u v ∘L T v w) := by
  classical
  rw [← blockOp_blockEntry (blockOp S ∘L blockOp T)]
  congr 1; ext u w; rw [blockEntry_comp]; simp_rw [blockEntry_blockOp]

private lemma blockOp_adjoint (T : V → V → (H →L[ℂ] H)) :
    ContinuousLinearMap.adjoint (blockOp T) =
      blockOp (fun u v ↦ ContinuousLinearMap.adjoint (T v u)) := by
  classical
  rw [← blockOp_blockEntry (ContinuousLinearMap.adjoint (blockOp T))]
  congr 1; ext u v; rw [blockEntry_adjoint, blockEntry_blockOp]

private noncomputable def matBlockOp (B : Matrix V V ℂ) :
    PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H) :=
  blockOp (fun u v ↦ B u v • (1 : H →L[ℂ] H))

omit [CompleteSpace H] in
private lemma blockEntry_matBlockOp [DecidableEq V] (B : Matrix V V ℂ) (u v : V) :
    blockEntry (matBlockOp B) u v = B u v • (1 : H →L[ℂ] H) :=
  blockEntry_blockOp _ u v

omit [CompleteSpace H] in
private lemma matBlockOp_one [DecidableEq V] :
    (matBlockOp (1 : Matrix V V ℂ) :
      PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) = 1 := by
  apply ContinuousLinearMap.ext; intro x
  apply PiLp.ext; intro u
  simp only [matBlockOp, blockOp_apply, Matrix.one_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ huv; simp [Ne.symm huv]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

omit [CompleteSpace H] in
private lemma matBlockOp_mul (B₁ B₂ : Matrix V V ℂ) :
    (matBlockOp (B₁ * B₂) :
      PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) =
      matBlockOp B₁ ∘L matBlockOp B₂ := by
  dsimp only [matBlockOp]; rw [blockOp_comp]; congr 1; ext u w ξ
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, sum_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self]

private lemma matBlockOp_conjTranspose (B : Matrix V V ℂ) :
    (matBlockOp (Bᴴ) :
      PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) =
      ContinuousLinearMap.adjoint (matBlockOp B) := by
  dsimp only [matBlockOp]; rw [blockOp_adjoint]; congr 1; ext u v
  apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [Matrix.conjTranspose_apply, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]

omit [CompleteSpace H] in
private lemma matBlockOp_sub (B₁ B₂ : Matrix V V ℂ) :
    (matBlockOp (B₁ - B₂) :
      PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) =
      matBlockOp B₁ - matBlockOp B₂ := by
  apply ContinuousLinearMap.ext; intro x
  apply PiLp.ext; intro u
  simp [matBlockOp, blockOp_apply, sub_smul, Finset.sum_sub_distrib]

private noncomputable def diagOp [DecidableEq V] (a : V → (H →L[ℂ] H)) :
    PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H) :=
  blockOp (fun u v ↦ if u = v then a u else 0)

omit [CompleteSpace H] in
private lemma blockEntry_diagOp [DecidableEq V] (a : V → (H →L[ℂ] H)) (u v : V) :
    blockEntry (diagOp a) u v = if u = v then a u else 0 :=
  blockEntry_blockOp _ u v

omit [CompleteSpace H] in
private lemma diagOp_comp_diagOp [DecidableEq V] (a b : V → (H →L[ℂ] H)) :
    diagOp a ∘L diagOp b = diagOp (fun u ↦ a u ∘L b u) := by
  dsimp only [diagOp]; rw [blockOp_comp]; congr 1; ext u w ξ
  by_cases huw : u = w
  · subst huw; simp only [↓reduceIte, sum_apply, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hui; simp [hui]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  · simp only [huw, ↓reduceIte, sum_apply, zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [huw]
    · simp [huv]

private lemma diagOp_adjoint [DecidableEq V] (a : V → (H →L[ℂ] H)) :
    ContinuousLinearMap.adjoint (diagOp a) =
      diagOp (fun u ↦ ContinuousLinearMap.adjoint (a u)) := by
  dsimp only [diagOp]; rw [blockOp_adjoint]; congr 1; ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

omit [CompleteSpace H] in
private lemma commute_matBlockOp_diagOp_const [DecidableEq V] (B : Matrix V V ℂ) (y : H →L[ℂ] H) :
    Commute (matBlockOp B) (diagOp fun _ : V ↦ y) := by
  rw [commute_iff_eq]
  change (matBlockOp B : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) ∘L
    diagOp (fun _ ↦ y) = diagOp (fun _ ↦ y) ∘L matBlockOp B
  dsimp only [matBlockOp, diagOp]; rw [blockOp_comp, blockOp_comp]; congr 1; ext u w ξ
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  have hl : (∑ v : V, (B u v • (1 : H →L[ℂ] H)) ((if v = w then y else 0) ξ)) =
      B u w • y ξ := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro v _ hvw; simp [hvw]
    · intro hw; exact (hw (Finset.mem_univ w)).elim
  have hr : (∑ v : V, (if u = v then y else 0) ((B v w • (1 : H →L[ℂ] H)) ξ)) =
      B u w • y ξ := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  exact hl.trans hr.symm

omit [CompleteSpace H] in
private lemma commute_diagOp_diagOp_const [DecidableEq V] {a : V → (H →L[ℂ] H)} {y : H →L[ℂ] H}
    (hcomm : ∀ u : V, Commute (a u) y) :
    Commute (diagOp a) (diagOp fun _ : V ↦ y) := by
  rw [commute_iff_eq]
  change (diagOp a : PiLp 2 (fun _ : V ↦ H) →L[ℂ] PiLp 2 (fun _ : V ↦ H)) ∘L
    diagOp (fun _ ↦ y) = diagOp (fun _ ↦ y) ∘L diagOp a
  rw [diagOp_comp_diagOp, diagOp_comp_diagOp]; congr 1; ext u x
  exact DFunLike.congr_fun (hcomm u).eq x

private lemma commute_polarFactor_of_commute_and_adjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T Y : E →L[ℂ] E} (hYT : Commute Y T) (hYadjT : Commute (ContinuousLinearMap.adjoint Y) T) :
    Commute Y T.polarFactor := by
  have hYT' : Y ∘L T = T ∘L Y := hYT.eq
  have hTadjY : ContinuousLinearMap.adjoint T ∘L Y = Y ∘L ContinuousLinearMap.adjoint T := by
    change ContinuousLinearMap.adjoint T * Y = Y * ContinuousLinearMap.adjoint T
    rw [← ContinuousLinearMap.star_eq_adjoint]
    have h1 := congrArg star hYadjT.eq
    rw [← ContinuousLinearMap.star_eq_adjoint] at h1
    simpa only [star_mul, star_star] using h1
  have hgram : Commute Y (ContinuousLinearMap.adjoint T ∘L T) := by
    rw [commute_iff_eq]
    change Y ∘L (ContinuousLinearMap.adjoint T ∘L T) = (ContinuousLinearMap.adjoint T ∘L T) ∘L Y
    calc Y ∘L (ContinuousLinearMap.adjoint T ∘L T)
        = (Y ∘L ContinuousLinearMap.adjoint T) ∘L T := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (ContinuousLinearMap.adjoint T ∘L Y) ∘L T := by rw [← hTadjY]
      _ = ContinuousLinearMap.adjoint T ∘L (Y ∘L T) := ContinuousLinearMap.comp_assoc _ _ _
      _ = (ContinuousLinearMap.adjoint T ∘L T) ∘L Y := by
          rw [hYT', ← ContinuousLinearMap.comp_assoc]
  have hmod : Y ∘L T.modulus = T.modulus ∘L Y := (T.commute_modulus_of_commute hgram).eq
  have hker : ∀ x ∈ T.ker, Y (T.polarFactor x) = T.polarFactor (Y x) := fun x hx ↦ by
    have hYx : Y x ∈ T.ker := by
      change T (Y x) = 0
      calc T (Y x) = (T ∘L Y) x := rfl
        _ = Y (T x) := congrFun (congrArg DFunLike.coe hYT'.symm) x
        _ = 0 := by rw [show T x = 0 from hx, map_zero]
    rw [T.polarFactor_apply_of_mem_ker hx, T.polarFactor_apply_of_mem_ker hYx, map_zero]
  have hrange : ∀ z : E, Y (T.polarFactor (T.modulus z)) = T.polarFactor (Y (T.modulus z)) :=
    fun z ↦ by
      rw [T.polarFactor_modulus_apply]
      calc Y (T z) = T (Y z) := congrFun (congrArg DFunLike.coe hYT') z
        _ = T.polarFactor (T.modulus (Y z)) := (T.polarFactor_modulus_apply (Y z)).symm
        _ = T.polarFactor (Y (T.modulus z)) :=
            congrArg T.polarFactor (congrFun (congrArg DFunLike.coe hmod.symm) z)
  have horth : ∀ x ∈ T.kerᗮ, Y (T.polarFactor x) = T.polarFactor (Y x) := by
    have hcl : T.modulus.range.topologicalClosure ≤
        {x : E | Y (T.polarFactor x) = T.polarFactor (Y x)} :=
      closure_minimal (fun _ ⟨z, hz⟩ ↦ hz ▸ hrange z)
        (isClosed_eq (Y ∘L T.polarFactor).continuous (T.polarFactor ∘L Y).continuous)
    intro x hx; rw [← T.topologicalClosure_range_modulus] at hx; exact hcl hx
  rw [commute_iff_eq]; ext x
  have hd : T.ker.starProjection x + T.kerᗮ.starProjection x = x :=
    T.ker.starProjection_add_starProjection_orthogonal x
  calc (Y ∘L T.polarFactor) x
      = Y (T.polarFactor (T.ker.starProjection x)) +
          Y (T.polarFactor (T.kerᗮ.starProjection x)) := by
        conv_lhs => rw [ContinuousLinearMap.comp_apply, ← hd, map_add, map_add]
    _ = T.polarFactor (Y (T.ker.starProjection x)) +
          T.polarFactor (Y (T.kerᗮ.starProjection x)) := by
        rw [hker _ (T.ker.starProjection_apply_mem x), horth _ (T.kerᗮ.starProjection_apply_mem x)]
    _ = (T.polarFactor ∘L Y) x := by
        rw [← map_add, ← map_add, hd, ContinuousLinearMap.comp_apply]

private lemma blockEntry_polarFactor_matBlockOp_diagOp_mem [DecidableEq V]
    (M : VonNeumannAlgebra H) (B : Matrix V V ℂ) (a : V → M) (u v : V) :
    blockEntry ((matBlockOp B ∘L diagOp fun w : V ↦ (a w : H →L[ℂ] H)).polarFactor) u v ∈ M := by
  generalize hT : matBlockOp B ∘L diagOp (fun w : V ↦ (a w : H →L[ℂ] H)) = T
  suffices hmem : blockEntry T.polarFactor u v ∈ M.commutant.commutant by
    rwa [M.commutant_commutant] at hmem
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff]
  intro y hy
  rw [VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff] at hy
  have hcomm_y : ∀ w : V, Commute ((a w : M) : H →L[ℂ] H) y := fun w ↦
    (commute_iff_eq _ _).mpr (hy (a w : H →L[ℂ] H) (a w).2)
  have hcomm_ystar : ∀ w : V,
      Commute ((a w : M) : H →L[ℂ] H) (ContinuousLinearMap.adjoint y) := fun w ↦ by
    have hz : star (a w : H →L[ℂ] H) * y = y * star (a w : H →L[ℂ] H) :=
      hy ((star (a w) : M) : H →L[ℂ] H) (star (a w)).2
    have hstar := congrArg star hz
    simp only [star_mul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at hstar
    exact (commute_iff_eq _ _).mpr hstar.symm
  have hY_T : Commute (diagOp fun _ : V ↦ y) T := by
    rw [commute_iff_eq, ← hT]
    have h1 : diagOp (fun _ : V ↦ y) ∘L matBlockOp B = matBlockOp B ∘L diagOp (fun _ : V ↦ y) :=
      (commute_matBlockOp_diagOp_const B y).symm.eq
    have h2 : diagOp (fun _ : V ↦ y) ∘L diagOp (fun w : V ↦ (a w : H →L[ℂ] H)) =
        diagOp (fun w : V ↦ (a w : H →L[ℂ] H)) ∘L diagOp (fun _ : V ↦ y) :=
      (commute_diagOp_diagOp_const hcomm_y).symm.eq
    change diagOp (fun _ ↦ y) ∘L (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) =
      (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) ∘L diagOp (fun _ ↦ y)
    calc diagOp (fun _ ↦ y) ∘L (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H))
        = (diagOp (fun _ ↦ y) ∘L matBlockOp B) ∘L diagOp (fun w ↦ (a w : H →L[ℂ] H)) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (matBlockOp B ∘L diagOp (fun _ ↦ y)) ∘L diagOp (fun w ↦ (a w : H →L[ℂ] H)) := by
          rw [h1]
      _ = matBlockOp B ∘L (diagOp (fun _ ↦ y) ∘L diagOp (fun w ↦ (a w : H →L[ℂ] H))) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = matBlockOp B ∘L (diagOp (fun w ↦ (a w : H →L[ℂ] H)) ∘L diagOp (fun _ ↦ y)) := by
          rw [h2]
      _ = (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) ∘L diagOp (fun _ ↦ y) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hYadj_T : Commute (ContinuousLinearMap.adjoint (diagOp fun _ : V ↦ y)) T := by
    rw [commute_iff_eq, ← hT, diagOp_adjoint]
    have h1 : diagOp (fun _ : V ↦ ContinuousLinearMap.adjoint y) ∘L matBlockOp B =
        matBlockOp B ∘L diagOp (fun _ : V ↦ ContinuousLinearMap.adjoint y) :=
      (commute_matBlockOp_diagOp_const B (ContinuousLinearMap.adjoint y)).symm.eq
    have h2 : diagOp (fun _ : V ↦ ContinuousLinearMap.adjoint y) ∘L
          diagOp (fun w : V ↦ (a w : H →L[ℂ] H)) =
        diagOp (fun w : V ↦ (a w : H →L[ℂ] H)) ∘L
          diagOp (fun _ : V ↦ ContinuousLinearMap.adjoint y) :=
      (commute_diagOp_diagOp_const hcomm_ystar).symm.eq
    change diagOp (fun _ ↦ ContinuousLinearMap.adjoint y) ∘L
        (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) =
      (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) ∘L
        diagOp (fun _ ↦ ContinuousLinearMap.adjoint y)
    calc diagOp (fun _ ↦ ContinuousLinearMap.adjoint y) ∘L
          (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H))
        = (diagOp (fun _ ↦ ContinuousLinearMap.adjoint y) ∘L matBlockOp B) ∘L
            diagOp (fun w ↦ (a w : H →L[ℂ] H)) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (matBlockOp B ∘L diagOp (fun _ ↦ ContinuousLinearMap.adjoint y)) ∘L
            diagOp (fun w ↦ (a w : H →L[ℂ] H)) := by
          rw [h1]
      _ = matBlockOp B ∘L (diagOp (fun _ ↦ ContinuousLinearMap.adjoint y) ∘L
            diagOp (fun w ↦ (a w : H →L[ℂ] H))) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = matBlockOp B ∘L (diagOp (fun w ↦ (a w : H →L[ℂ] H)) ∘L
            diagOp (fun _ ↦ ContinuousLinearMap.adjoint y)) := by
          rw [h2]
      _ = (matBlockOp B ∘L diagOp fun w ↦ (a w : H →L[ℂ] H)) ∘L
            diagOp (fun _ ↦ ContinuousLinearMap.adjoint y) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm
  have hcomm := (commute_polarFactor_of_commute_and_adjoint hY_T hYadj_T).eq
  ext ξ
  have h1 : (diagOp (fun _ : V ↦ y) (T.polarFactor (coordIn v ξ))) u =
      (T.polarFactor (diagOp (fun _ : V ↦ y) (coordIn v ξ))) u :=
    congrFun (congrArg WithLp.ofLp (congrArg (fun f ↦ f (coordIn v ξ)) hcomm)) u
  have hright : (T.polarFactor (diagOp (fun _ : V ↦ y) (coordIn v ξ))) u =
      blockEntry T.polarFactor u v (y ξ) := by
    have hin : diagOp (fun _ : V ↦ y) (coordIn v ξ) = coordIn v (y ξ) := by
      ext w; simp only [diagOp, blockOp_apply, coordIn_apply]
      rw [Finset.sum_eq_single v]
      · by_cases hwv : w = v <;> simp [hwv]
      · intro b _ hbv; by_cases hwb : w = b <;> simp [hwb, hbv]
      · intro hv; exact (hv (Finset.mem_univ v)).elim
    rw [hin]; rfl
  have hleft : (diagOp (fun _ : V ↦ y) (T.polarFactor (coordIn v ξ))) u =
      y (blockEntry T.polarFactor u v ξ) := by
    dsimp only [diagOp]
    rw [blockOp_apply, Finset.sum_eq_single u]
    · simp [blockEntry_apply]
    · intro b _ hbu; simp only [hbu.symm, ↓reduceIte, zero_apply]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  rw [hleft, hright] at h1
  exact h1

private lemma sum_tracialState_color_le_inertialUpperCount
    [DecidableEq V] [Nonempty V] (M : VonNeumannAlgebra H) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k c : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    {P : V → Fin c → M} (hP_proj : ∀ v s, _root_.IsStarProjection (P v s))
    (hP_orth : ∀ v w s, v ≠ w → G.edist v w ≤ k → P v s * P w s = 0) (s : Fin c) :
    ∑ u : V, (τ (P u s)).re ≤ (inertialUpperCount G p : ℝ) := by
  let M₁ : Matrix V V ℝ := shiftedZeroDiagMatrix G p
  let hM₁ : M₁.IsHermitian := isHermitian_shiftedZeroDiagMatrix G p
  let M₁C : Matrix V V ℂ := M₁.map (algebraMap ℝ ℂ)
  let hM₁C : M₁C.IsHermitian := hM₁.map_algebraMap_real
  let U : Matrix V V ℂ := (hM₁C.eigenvectorUnitary : Matrix V V ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM₁C.eigenvectorUnitary.2
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM₁C.eigenvectorUnitary
  let lam : V → ℝ := hM₁C.eigenvalues
  have hM₁C_diag : M₁C = U * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def] using hM₁C.spectral_theorem
  let Dpos : Matrix V V ℂ := Matrix.diagonal fun j : V ↦ if 0 ≤ lam j then (1 : ℂ) else 0
  let Ppos_mat : Matrix V V ℂ := U * Dpos * Uᴴ
  have hDpos_idem : Dpos * Dpos = Dpos := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h : 0 ≤ lam i <;> simp [Dpos, h]
    · simp [Dpos, hij]
  have hDpos_herm : Dposᴴ = Dpos := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h : 0 ≤ lam i <;> simp [Dpos, h]
    · simp [Dpos, hij, Ne.symm hij]
  have hPpos_idem : Ppos_mat * Ppos_mat = Ppos_mat := by
    calc Ppos_mat * Ppos_mat
        = U * Dpos * (Uᴴ * U) * Dpos * Uᴴ := by simp only [Ppos_mat, Matrix.mul_assoc]
      _ = U * (Dpos * Dpos) * Uᴴ := by
          rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Ppos_mat := by rw [hDpos_idem]
  have hPpos_herm : Ppos_matᴴ = Ppos_mat := by
    simp only [Ppos_mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDpos_herm,
      Matrix.mul_assoc]
  have hPpos_comm : Ppos_mat * M₁C = M₁C * Ppos_mat := by
    have hD_comm :
        Dpos * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) =
          Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * Dpos := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Dpos, mul_comm]
      · simp [Dpos, hij]
    calc Ppos_mat * M₁C
        = U * Dpos * (Uᴴ * U) * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * Uᴴ := by
            simp only [Ppos_mat, hM₁C_diag, Matrix.mul_assoc]
      _ = U * (Dpos * Matrix.diagonal (fun j : V ↦ (lam j : ℂ))) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * Dpos) * Uᴴ := by rw [hD_comm]
      _ = U * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * (Uᴴ * U) * Dpos * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M₁C * Ppos_mat := by simp only [Ppos_mat, hM₁C_diag, Matrix.mul_assoc]
  let R_mat : Matrix V V ℂ :=
    U * Matrix.diagonal fun j : V ↦ if 0 ≤ lam j then (0 : ℂ) else (Real.sqrt (-lam j) : ℂ)
  have h1D : 1 - Dpos = Matrix.diagonal (fun j : V ↦ if 0 ≤ lam j then (0 : ℂ) else 1) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases h : 0 ≤ lam i <;> simp [Dpos, h]
    · simp [Dpos, hij]
  have h1P : 1 - Ppos_mat = U * (1 - Dpos) * Uᴴ := by
    calc 1 - Ppos_mat = U * Uᴴ - U * Dpos * Uᴴ := by rw [hUU]
      _ = U * (Uᴴ - Dpos * Uᴴ) := by rw [Matrix.mul_assoc, ← Matrix.mul_sub]
      _ = U * (1 * Uᴴ - Dpos * Uᴴ) := by rw [Matrix.one_mul]
      _ = U * (1 - Dpos) * Uᴴ := by rw [← Matrix.sub_mul, Matrix.mul_assoc]
  have hneg_part : (1 - Ppos_mat) * M₁C * (1 - Ppos_mat) = -(R_mat * R_matᴴ) := by
    have hdiag_neg :
        (1 - Dpos) * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * (1 - Dpos) =
          -(Matrix.diagonal (fun j : V ↦ if 0 ≤ lam j then (0 : ℂ) else (Real.sqrt (-lam j) : ℂ)) *
            (Matrix.diagonal
              (fun j : V ↦ if 0 ≤ lam j then (0 : ℂ) else (Real.sqrt (-lam j) : ℂ)))ᴴ) := by
      rw [h1D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h : 0 ≤ lam i
        · simp [h]
        · have hneg : 0 ≤ -lam i := by linarith
          have hsq :
              (Real.sqrt (-lam i) : ℂ) * star (Real.sqrt (-lam i) : ℂ) = -(lam i : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hneg, Complex.ofReal_neg]
          simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, Pi.star_apply, h, ↓reduceIte,
            one_mul, mul_one, hsq, neg_neg]
      · simp [hij]
    calc (1 - Ppos_mat) * M₁C * (1 - Ppos_mat)
        = U * (1 - Dpos) * (Uᴴ * U) * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) *
            (Uᴴ * U) * (1 - Dpos) * Uᴴ := by
            simp only [h1P, hM₁C_diag, Matrix.mul_assoc]
      _ = U * ((1 - Dpos) * Matrix.diagonal (fun j : V ↦ (lam j : ℂ)) * (1 - Dpos)) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = -(R_mat * R_matᴴ) := by
            rw [hdiag_neg]
            simp only [R_mat, Matrix.conjTranspose_mul, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc]
  let E := PiLp 2 (fun _ : V ↦ H)
  let Ppos_op : E →L[ℂ] E := matBlockOp Ppos_mat
  let M₁_op : E →L[ℂ] E := matBlockOp M₁C
  let R_op : E →L[ℂ] E := matBlockOp R_mat
  let Q : E →L[ℂ] E := diagOp fun u : V ↦ (P u s : H →L[ℂ] H)
  have hPpos_op_idem : Ppos_op ∘L Ppos_op = Ppos_op := by rw [← matBlockOp_mul, hPpos_idem]
  have hPpos_op_adj : ContinuousLinearMap.adjoint Ppos_op = Ppos_op := by
    rw [← matBlockOp_conjTranspose, hPpos_herm]
  have hQ_idem : Q ∘L Q = Q := by
    dsimp only [Q]; rw [diagOp_comp_diagOp]; congr 1; ext u y
    obtain ⟨hid, _⟩ := hP_proj u s
    exact DFunLike.congr_fun (congrArg Subtype.val hid.eq) y
  have hQ_adj : ContinuousLinearMap.adjoint Q = Q := by
    dsimp only [Q]; rw [diagOp_adjoint]; congr 1; ext u y
    rw [← ContinuousLinearMap.star_eq_adjoint]
    obtain ⟨_, hsa⟩ := hP_proj u s
    exact DFunLike.congr_fun (congrArg Subtype.val hsa) y
  have hQMQ : Q ∘L M₁_op ∘L Q = 0 := by
    ext x u
    simp only [Q, M₁_op, diagOp, matBlockOp, ContinuousLinearMap.comp_apply, zero_apply,
      PiLp.zero_apply]
    rw [blockOp_apply, Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      rw [blockOp_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, map_sum, map_smul]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      rw [blockOp_apply, Finset.sum_eq_single w]
      · simp only [↓reduceIte]
        by_cases huw : u = w
        · subst huw
          have h0 : M₁C u u = 0 := by simp [M₁C, M₁, shiftedZeroDiagMatrix_diag_eq_zero]
          simp [h0]
        · by_cases hed : G.edist u w ≤ k
          · have horth_op : ((P u s : H →L[ℂ] H) ((P w s : H →L[ℂ] H) (x.ofLp w))) = 0 := by
              change ((P u s * P w s : M) : H →L[ℂ] H) (x.ofLp w) = 0
              rw [hP_orth u w s huw hed]; simp
            rw [horth_op, smul_zero]
          · have hna : ¬ (G.graphPower k).Adj u w := by
              rw [SimpleGraph.graphPower_adj]; exact fun h ↦ hed h.2
            have h0 : M₁C u w = 0 := by
              simp [M₁C, M₁, shiftedZeroDiagMatrix_apply_eq_zero_of_not_graphPower_adj G hp huw hna]
            simp [h0]
      · intro z _ hwz; simp only [hwz.symm, ↓reduceIte, zero_apply]
      · intro hw; exact (hw (Finset.mem_univ w)).elim
    · intro v _ huv; simp only [huv.symm, ↓reduceIte, zero_apply]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  have hneg_op : (1 - Ppos_op) ∘L M₁_op ∘L (1 - Ppos_op) =
      -(R_op ∘L ContinuousLinearMap.adjoint R_op) := by
    have h1 : (1 - Ppos_op : E →L[ℂ] E) = matBlockOp (1 - Ppos_mat) := by
      rw [← matBlockOp_one, ← matBlockOp_sub]
    rw [h1, ← matBlockOp_mul, ← matBlockOp_mul, ← Matrix.mul_assoc, hneg_part,
      ← matBlockOp_conjTranspose, ← matBlockOp_mul]
    ext x u; simp [matBlockOp, blockOp_apply]
  have hker_eq : (Ppos_op ∘L Q).ker = Q.ker := by
    refine le_antisymm ?_ (fun x hx ↦ by
      change Ppos_op (Q x) = 0; have hx0 : Q x = 0 := hx; rw [hx0, map_zero])
    intro x hx; change Q x = 0
    have hPposQx : Ppos_op (Q x) = 0 := hx
    have h1PposQx : (1 - Ppos_op) (Q x) = Q x := by simp [hPposQx]
    have hinner0 : ⟪Q x, M₁_op (Q x)⟫_ℂ = 0 := by
      calc ⟪Q x, M₁_op (Q x)⟫_ℂ
          = ⟪x, ContinuousLinearMap.adjoint Q (M₁_op (Q x))⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right Q x _).symm
        _ = ⟪x, (Q ∘L M₁_op ∘L Q) x⟫_ℂ := by rw [hQ_adj]; rfl
        _ = 0 := by rw [hQMQ]; simp
    have hR0 : ContinuousLinearMap.adjoint R_op (Q x) = 0 := by
      have h1 : ⟪Q x, ((1 - Ppos_op) ∘L M₁_op ∘L (1 - Ppos_op)) (Q x)⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1PposQx,
          sub_apply, one_apply_eq_self, inner_sub_right, hinner0, zero_sub,
          neg_eq_zero, ← ContinuousLinearMap.adjoint_inner_left Ppos_op, hPpos_op_adj, hPposQx,
          inner_zero_left]
      rw [hneg_op, neg_apply, inner_neg_right, neg_eq_zero] at h1
      change ⟪Q x, R_op (ContinuousLinearMap.adjoint R_op (Q x))⟫_ℂ = 0 at h1
      rw [← ContinuousLinearMap.adjoint_inner_left R_op] at h1
      exact inner_self_eq_zero.mp h1
    have hRmat_zero : ∀ j : V, ¬ 0 ≤ lam j →
        (∑ v : V, star (U v j) • (Q x v)) = 0 := by
      intro j hj
      have hcoord : ContinuousLinearMap.adjoint R_op (Q x) j = 0 := by rw [hR0]; rfl
      rw [← matBlockOp_conjTranspose] at hcoord
      change ∑ v : V, (R_matᴴ j v • (1 : H →L[ℂ] H)) (Q x v) = 0 at hcoord
      have hR_entry : ∀ v : V, R_matᴴ j v =
          ((Real.sqrt (-lam j) : ℝ) : ℂ) * star (U v j) := fun v ↦ by
        simp [R_mat, Matrix.mul_apply, Matrix.diagonal_apply, hj, Complex.conj_ofReal, mul_comm]
      have hsc : ((Real.sqrt (-lam j) : ℝ) : ℂ) • ∑ v : V, star (U v j) • Q x v = 0 := by
        calc ((Real.sqrt (-lam j) : ℝ) : ℂ) • ∑ v : V, star (U v j) • Q x v
            = ∑ v : V, (((Real.sqrt (-lam j) : ℝ) : ℂ) * star (U v j)) • Q x v := by
              rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
          _ = ∑ v : V, (R_matᴴ j v • (1 : H →L[ℂ] H)) (Q x v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [hR_entry v]; simp
          _ = 0 := hcoord
      have hsqrt_ne : ((Real.sqrt (-lam j) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
      exact (smul_eq_zero.mp hsc).resolve_left hsqrt_ne
    have h1Ppos_zero : (1 - Ppos_op) (Q x) = 0 := by
      have h1 : (1 - Ppos_op : E →L[ℂ] E) = matBlockOp (U * (1 - Dpos) * Uᴴ) := by
        rw [← matBlockOp_one, ← matBlockOp_sub, h1P]
      rw [h1]; ext u
      change ∑ v : V, ((U * (1 - Dpos) * Uᴴ) u v • (1 : H →L[ℂ] H)) (Q x v) = 0
      have h1D_entry : ∀ v : V, (U * (1 - Dpos) * Uᴴ) u v =
          ∑ j : V, U u j * ((if 0 ≤ lam j then (0 : ℂ) else 1) * star (U v j)) := fun v ↦ by
        rw [h1D]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k_1 _ hkj; simp [hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hterm : ∀ v : V,
          ((U * (1 - Dpos) * Uᴴ) u v • (1 : H →L[ℂ] H)) (Q x v) =
            ∑ j : V, U u j • ((if 0 ≤ lam j then (0 : ℂ) else 1) • (star (U v j) • Q x v)) :=
        fun v ↦ by
          rw [h1D_entry v, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul, mul_smul]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.smul_sum, ← Finset.smul_sum]
      by_cases hj : 0 ≤ lam j
      · simp [hj]
      · simp only [hj, ↓reduceIte, one_smul]; rw [hRmat_zero j hj, smul_zero]
    rwa [h1PposQx] at h1Ppos_zero
  let W : E →L[ℂ] E := (Ppos_op ∘L Q).polarFactor
  let W_M : V → V → M := fun u v ↦
    ⟨blockEntry W u v, blockEntry_polarFactor_matBlockOp_diagOp_mem M Ppos_mat (fun w ↦ P w s) u v⟩
  have hWW_Q : ContinuousLinearMap.adjoint W ∘L W = Q := by
    dsimp only [W]; rw [(Ppos_op ∘L Q).adjoint_polarFactor_comp_polarFactor]
    have hQproj : IsStarProjection Q :=
      ⟨hQ_idem, by rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact hQ_adj⟩
    obtain ⟨_, hQeq⟩ := isStarProjection_iff_eq_starProjection_range.mp hQproj
    have hsub : (Ppos_op ∘L Q).kerᗮ = Q.range := by
      rw [hker_eq, ← Q.range.orthogonal_orthogonal, Q.orthogonal_range, hQ_adj]
    have hsp : (Ppos_op ∘L Q).kerᗮ.starProjection = Q.range.starProjection := by congr 1
    rw [hsp, ← hQeq]
  have hPpos_W : ∀ x : E, Ppos_op (W x) = W x := by
    let T := Ppos_op ∘L Q
    have hker : ∀ x ∈ T.ker, Ppos_op (T.polarFactor x) = T.polarFactor x := fun x hx ↦ by
      rw [T.polarFactor_apply_of_mem_ker hx, map_zero]
    have hrange : ∀ z : E, Ppos_op (T.polarFactor (T.modulus z)) = T.polarFactor (T.modulus z) :=
      fun z ↦ by
        rw [T.polarFactor_modulus_apply]
        exact congrFun (congrArg DFunLike.coe hPpos_op_idem) (Q z)
    have horth : ∀ x ∈ T.kerᗮ, Ppos_op (T.polarFactor x) = T.polarFactor x := by
      have hcl : T.modulus.range.topologicalClosure ≤
          {x : E | Ppos_op (T.polarFactor x) = T.polarFactor x} :=
        closure_minimal (fun _ ⟨z, hz⟩ ↦ hz ▸ hrange z)
          (isClosed_eq (Ppos_op ∘L T.polarFactor).continuous T.polarFactor.continuous)
      intro x hx; rw [← T.topologicalClosure_range_modulus] at hx; exact hcl hx
    intro x
    have hd : T.ker.starProjection x + T.kerᗮ.starProjection x = x :=
      T.ker.starProjection_add_starProjection_orthogonal x
    calc Ppos_op (W x)
        = Ppos_op (T.polarFactor (T.ker.starProjection x)) +
            Ppos_op (T.polarFactor (T.kerᗮ.starProjection x)) := by
          conv_lhs => rw [← hd, map_add, map_add]
      _ = T.polarFactor (T.ker.starProjection x) +
            T.polarFactor (T.kerᗮ.starProjection x) := by
          rw [hker _ (T.ker.starProjection_apply_mem x),
            horth _ (T.kerᗮ.starProjection_apply_mem x)]
      _ = W x := by
          conv_rhs => rw [← hd, map_add]
  have hWW_le_Ppos : W ∘L ContinuousLinearMap.adjoint W ≤ Ppos_op := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
    let K_cl : Submodule ℂ E := (Ppos_op ∘L Q).range.topologicalClosure
    let U_proj : E →L[ℂ] E := K_cl.starProjection
    have hU_proj : IsStarProjection U_proj := isStarProjection_starProjection (U := K_cl)
    have hWU : W ∘L ContinuousLinearMap.adjoint W = U_proj :=
      (Ppos_op ∘L Q).polarFactor_comp_adjoint_polarFactor
    have hU_idem : U_proj ∘L U_proj = U_proj := by
      obtain ⟨hid, _⟩ := hU_proj
      exact hid.eq
    have hU_adj : ContinuousLinearMap.adjoint U_proj = U_proj := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      obtain ⟨_, hsa⟩ := hU_proj
      exact hsa
    refine ⟨?_, fun x ↦ ?_⟩
    · intro η ζ
      rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_left,
        map_sub, hPpos_op_adj, hWU, hU_adj]
    · have hPpos_U : ∀ z : E, Ppos_op (U_proj z) = U_proj z := fun z ↦ by
        rw [← hWU, ContinuousLinearMap.comp_apply, hPpos_W]
      have hU_Ppos : U_proj (Ppos_op x) = U_proj x := by
        have h1 : U_proj (Ppos_op x) = Ppos_op (U_proj x) := by
          apply ext_inner_right ℂ; intro y
          calc ⟪U_proj (Ppos_op x), y⟫_ℂ
              = ⟪x, Ppos_op (U_proj y)⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right U_proj, hU_adj,
                  ← ContinuousLinearMap.adjoint_inner_right Ppos_op, hPpos_op_adj]
            _ = ⟪x, U_proj y⟫_ℂ := by rw [hPpos_U y]
            _ = ⟪U_proj x, y⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_left U_proj, hU_adj]
            _ = ⟪Ppos_op (U_proj x), y⟫_ℂ := by rw [hPpos_U x]
        exact h1.trans (hPpos_U x)
      have h1 :
          ⟪(W ∘L ContinuousLinearMap.adjoint W) x, x⟫_ℂ = ⟪Ppos_op x, U_proj (Ppos_op x)⟫_ℂ := by
        rw [hWU, hU_Ppos]
        calc ⟪U_proj x, x⟫_ℂ
            = ⟪x, U_proj x⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left U_proj, hU_adj]
          _ = ⟪x, Ppos_op (U_proj x)⟫_ℂ := by rw [hPpos_U x]
          _ = ⟪Ppos_op x, U_proj x⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right Ppos_op, hPpos_op_adj]
      have h2 : ⟪Ppos_op x, x⟫_ℂ = ⟪Ppos_op x, Ppos_op x⟫_ℂ := by
        calc ⟪Ppos_op x, x⟫_ℂ = ⟪(Ppos_op ∘L Ppos_op) x, x⟫_ℂ := by rw [hPpos_op_idem]
          _ = ⟪Ppos_op x, Ppos_op x⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply,
                ← ContinuousLinearMap.adjoint_inner_right Ppos_op, hPpos_op_adj]
      have h3 : ⟪Ppos_op x, (1 - U_proj) (Ppos_op x)⟫_ℂ =
          ⟪(1 - U_proj) (Ppos_op x), (1 - U_proj) (Ppos_op x)⟫_ℂ := by
        have hUU_id : ⟪U_proj (Ppos_op x), U_proj (Ppos_op x)⟫_ℂ =
            ⟪Ppos_op x, U_proj (Ppos_op x)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right U_proj, hU_adj,
            ← ContinuousLinearMap.comp_apply, hU_idem]
        have hsym : ⟪U_proj (Ppos_op x), Ppos_op x⟫_ℂ = ⟪Ppos_op x, U_proj (Ppos_op x)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left U_proj, hU_adj]
        simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
          hUU_id, hsym]
        ring
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, h1, h2,
        ← inner_sub_right]
      change 0 ≤ RCLike.re ⟪Ppos_op x, (1 - U_proj) (Ppos_op x)⟫_ℂ
      rw [h3]
      exact inner_self_nonneg
  have hsum_P : ∀ u : V, ∑ v : V, star (W_M v u) * W_M v u = P u s := by
    intro u; apply Subtype.ext
    have hblk := congrFun (congrFun (congrArg blockEntry hWW_Q) u) u
    rw [blockEntry_comp, blockEntry_diagOp] at hblk; simp only [↓reduceIte] at hblk; rw [← hblk]
    push_cast; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [blockEntry_adjoint]; rfl
  have hsum_le : ∀ v : V, ∑ u : V, W_M v u * star (W_M v u) ≤ (Ppos_mat v v) • (1 : M) := by
    intro v; rw [← Subtype.coe_le_coe]
    have hblk := blockEntry_le_of_le hWW_le_Ppos v
    rw [blockEntry_comp, blockEntry_matBlockOp] at hblk
    convert hblk using 1; push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [blockEntry_adjoint]; rfl
  have htrace_le : ∑ u : V, (τ (P u s)).re ≤ Ppos_mat.trace.re := by
    have hstep1 : (∑ u : V, τ (P u s)) = ∑ v : V, ∑ u : V, τ (W_M v u * star (W_M v u)) := by
      calc ∑ u : V, τ (P u s)
          = ∑ u : V, τ (∑ v : V, star (W_M v u) * W_M v u) :=
            Finset.sum_congr rfl fun u _ ↦ by rw [hsum_P u]
        _ = ∑ u : V, ∑ v : V, τ (star (W_M v u) * W_M v u) :=
            Finset.sum_congr rfl fun u _ ↦ map_sum τ _ _
        _ = ∑ v : V, ∑ u : V, τ (star (W_M v u) * W_M v u) := Finset.sum_comm
        _ = ∑ v : V, ∑ u : V, τ (W_M v u * star (W_M v u)) :=
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ hτ.map_mul_comm _ _
    have hstep2 : ∀ v : V, (∑ u : V, τ (W_M v u * star (W_M v u))).re ≤ (Ppos_mat v v).re :=
      fun v ↦ by
        have hle_c : ∑ u : V, τ (W_M v u * star (W_M v u)) ≤ Ppos_mat v v := by
          calc ∑ u : V, τ (W_M v u * star (W_M v u))
              = τ (∑ u : V, W_M v u * star (W_M v u)) := (map_sum τ _ _).symm
            _ ≤ τ ((Ppos_mat v v) • (1 : M)) := τ.monotone (hsum_le v)
            _ = Ppos_mat v v := by rw [map_smul, hτ.map_one, smul_eq_mul, mul_one]
        exact (Complex.le_def.mp hle_c).1
    calc ∑ u : V, (τ (P u s)).re
        = (∑ u : V, τ (P u s)).re := (Complex.re_sum _ _).symm
      _ = (∑ v : V, ∑ u : V, τ (W_M v u * star (W_M v u))).re := by rw [hstep1]
      _ = ∑ v : V, (∑ u : V, τ (W_M v u * star (W_M v u))).re := Complex.re_sum _ _
      _ ≤ ∑ v : V, (Ppos_mat v v).re := Finset.sum_le_sum fun v _ ↦ hstep2 v
      _ = Ppos_mat.trace.re := (Complex.re_sum _ _).symm
  have hPpos_tr : Ppos_mat.trace.re = (hM₁.nonnegInertia : ℝ) := by
    have htr_c : Ppos_mat.trace = (hM₁C.nonnegInertia : ℂ) := by
      calc Ppos_mat.trace
          = (Uᴴ * U * Dpos).trace := by
              dsimp only [Ppos_mat]; rw [Matrix.trace_mul_comm (U * Dpos) Uᴴ, ← Matrix.mul_assoc]
        _ = Dpos.trace := by rw [hU_mul, Matrix.one_mul]
        _ = (hM₁C.nonnegInertia : ℂ) := by
              simp [Matrix.trace, Dpos, Matrix.IsHermitian.nonnegInertia_def, lam]
    rw [htr_c, Complex.natCast_re, hM₁.nonnegInertia_map_algebraMap_real]
  exact htrace_le.trans (hPpos_tr ▸ Nat.cast_le.mpr
    (nonnegInertia_shiftedZeroDiagMatrix_le_inertialUpperCount G p))

/-- **Corollary 11**:
for any concrete von Neumann algebra `M : VonNeumannAlgebra H` equipped with a tracial state `τ`
and any `c`-outcome projection-valued distance-`k` coloring `P : V → Fin c → M` of a nonempty
finite simple graph `G`, every real polynomial `p` of degree at most `k` satisfies
`(Fintype.card V : ℝ) / (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤ (c : ℝ)`. -/
theorem firstInertial_le_tracialQuantumDistChromaticNumber
    [DecidableEq V] [Nonempty V] (M : VonNeumannAlgebra H) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k c : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    {P : V → Fin c → M} (hP_proj : ∀ v s, IsStarProjection (P v s))
    (hP_sum : ∀ v, ∑ s : Fin c, P v s = 1)
    (hP_orth : ∀ v w s, v ≠ w → G.edist v w ≤ k → P v s * P w s = 0) :
    (Fintype.card V : ℝ) /
        (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤
      (c : ℝ) := by
  have hsum_card : (Fintype.card V : ℝ) = ∑ s : Fin c, ∑ u : V, (τ (P u s)).re := by
    calc (Fintype.card V : ℝ)
        = ∑ u : V, (τ 1).re := by simp [hτ.map_one]
      _ = ∑ u : V, (τ (∑ s : Fin c, P u s)).re :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hP_sum u]
      _ = ∑ u : V, ∑ s : Fin c, (τ (P u s)).re :=
          Finset.sum_congr rfl fun u _ ↦ by rw [map_sum, Complex.re_sum]
      _ = ∑ s : Fin c, ∑ u : V, (τ (P u s)).re := Finset.sum_comm
  have hupper : (Fintype.card V : ℝ) ≤ (c : ℝ) * (inertialUpperCount G p : ℝ) := by
    rw [hsum_card]; refine (Finset.sum_le_sum fun s _ ↦
      sum_tracialState_color_le_inertialUpperCount M hτ G hp hP_proj hP_orth s).trans_eq ?_; simp
  have hp' : (-p).natDegree ≤ k := by simpa using hp
  have hlower : (Fintype.card V : ℝ) ≤ (c : ℝ) * (inertialLowerCount G p : ℝ) := by
    rw [← inertialUpperCount_neg, hsum_card]; refine (Finset.sum_le_sum fun s _ ↦
      sum_tracialState_color_le_inertialUpperCount M hτ G hp' hP_proj hP_orth s).trans_eq ?_; simp
  have hmin_pos : (0 : ℝ) < (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) := by
    rw [← Nat.cast_min]
    exact Nat.cast_pos.mpr (lt_min (inertialUpperCount_pos G p) (inertialLowerCount_pos G p))
  rw [div_le_iff₀ hmin_pos]
  rcases le_total (inertialUpperCount G p) (inertialLowerCount G p) with hle | hle
  · rw [← Nat.cast_min, min_eq_left hle]; exact hupper
  · rw [← Nat.cast_min, min_eq_right hle]; exact hlower

end TracialFirstInertial

/-! ### 2. Quantum and Classical First Inertial-Type Bounds (Theorems 10 & 2) -/

section QuantumAndClassicalFirstInertial

variable {V : Type*}

private noncomputable def matrixNormalizedTraceTop (d : ℕ) :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin d))) →ₚ[ℂ] ℂ :=
  let B := EuclideanSpace.basisFun (Fin d) ℂ
  let M : VonNeumannAlgebra (EuclideanSpace ℂ (Fin d)) := ⊤
  let toMat : (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrix B.toBasis B.toBasis).toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
  have h_entry : ∀ (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (i j : Fin d),
      toMat T i j = ⟪B i, T (B j)⟫_ℂ := fun T i j ↦ by
    simp only [toMat, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coeLM_apply, B, EuclideanSpace.basisFun_apply]
    rw [EuclideanSpace.inner_single_left]
    simp
  PositiveLinearMap.mk₀
    ((Matrix.normalizedTrace d).toLinearMap.comp (toMat.comp M.toStarSubalgebra.val.toLinearMap))
    (fun X hX ↦ by
      have hX_op : (0 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) ≤ X.1 :=
        Subtype.coe_le_coe.mpr hX
      rw [ContinuousLinearMap.nonneg_iff_isPositive] at hX_op
      have hmat_psd : (toMat X.1).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
        · ext i j
          rw [Matrix.conjTranspose_apply, h_entry X.1 j i, h_entry X.1 i j,
            RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            hX_op.isSelfAdjoint.adjoint_eq]
        · let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
          have hx_expand : x = ∑ j : Fin d, v j • B j := by
            ext i; simp [x, B, EuclideanSpace.basisFun_apply, Pi.single_apply]
          have hquad : star v ⬝ᵥ (toMat X.1 *ᵥ v) = ⟪x, X.1 x⟫_ℂ := by
            have h1 : star v ⬝ᵥ (toMat X.1 *ᵥ v) =
                ∑ i : Fin d, ∑ j : Fin d, star (v i) * (v j * ⟪B i, X.1 (B j)⟫_ℂ) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [h_entry X.1 i j, Pi.star_apply]; ring
            have h2 : ⟪x, X.1 x⟫_ℂ =
                ∑ i : Fin d, ∑ j : Fin d, star (v i) * (v j * ⟪B i, X.1 (B j)⟫_ℂ) := by
              conv_lhs => rw [hx_expand]
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def]
              ring
            exact h1.trans h2.symm
          rw [hquad, ← hX_op.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_right]
          exact hX_op.inner_nonneg_left x
      exact (Matrix.normalizedTrace d).map_nonneg (Matrix.nonneg_iff_posSemidef.mpr hmat_psd))

private lemma isTracialState_matrixNormalizedTraceTop (d : ℕ) [NeZero d] :
    (matrixNormalizedTraceTop d).IsTracialState := by
  let B := EuclideanSpace.basisFun (Fin d) ℂ
  have htr : (Matrix.normalizedTrace d).IsTracialState :=
    Matrix.isTracialState_normalizedTrace d
  refine ⟨?_, ?_⟩
  · change Matrix.normalizedTrace d
      (LinearMap.toMatrix B.toBasis B.toBasis (1 : Module.End ℂ (EuclideanSpace ℂ (Fin d)))) = 1
    rw [LinearMap.toMatrix_one]; exact htr.map_one
  · intro X Y
    have hcomp : ∀ A B' : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d),
        (A * B').toLinearMap = A.toLinearMap.comp B'.toLinearMap := fun _ _ ↦ rfl
    change Matrix.normalizedTrace d
        (LinearMap.toMatrix B.toBasis B.toBasis ((X.1 * Y.1).toLinearMap)) =
      Matrix.normalizedTrace d
        (LinearMap.toMatrix B.toBasis B.toBasis ((Y.1 * X.1).toLinearMap))
    rw [hcomp X.1 Y.1, hcomp Y.1 X.1, LinearMap.toMatrix_comp B.toBasis B.toBasis B.toBasis,
      LinearMap.toMatrix_comp B.toBasis B.toBasis B.toBasis]
    exact htr.map_mul_comm _ _

/-- **Theorem 10**:
for every nonempty finite simple graph `G`, distance threshold `k`, and real polynomial `p` of
degree at most `k`,
`(Fintype.card V : ℝ) / (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤`
`(G.quantumDistChromaticNumber k : ℝ)`. -/
theorem firstInertial_le_quantumDistChromaticNumber
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V : ℝ) /
        (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤
      (G.quantumDistChromaticNumber k : ℝ) := by
  obtain ⟨d, P, hP⟩ := (G.graphPower k).isQuantumColorable_quantumChromaticNumber
  rw [← G.isQuantumDistColoring_def, G.isQuantumDistColoring_iff] at hP
  rcases hP with ⟨hd, hP_proj, hP_sum, hP_orth⟩
  have : NeZero d := ⟨hd.ne'⟩
  let c := (G.graphPower k).quantumChromaticNumber
  let H := EuclideanSpace ℂ (Fin d)
  let M : VonNeumannAlgebra H := ⊤
  let toCLM : Matrix (Fin d) (Fin d) ℂ → (H →L[ℂ] H) :=
    fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have htoCLM_mul : ∀ A B : Matrix (Fin d) (Fin d) ℂ, toCLM (A * B) = toCLM A * toCLM B :=
    fun A B ↦ by
      apply ContinuousLinearMap.ext; intro x
      apply PiLp.ext; intro i
      rw [mul_apply_eq_comp]
      change (Matrix.toLpLin 2 2 (A * B) x).ofLp i =
        (Matrix.toLpLin 2 2 A (Matrix.toLpLin 2 2 B x)).ofLp i
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  let P_op : V → Fin c → (⊤ : VonNeumannAlgebra H) := fun v s ↦
    ⟨toCLM (P v s), VonNeumannAlgebra.mem_top⟩
  have hP_op_proj : ∀ v s, _root_.IsStarProjection (P_op v s) := fun v s ↦
    { isIdempotentElem := Subtype.ext (by
        change toCLM (P v s) * toCLM (P v s) = toCLM (P v s)
        rw [← htoCLM_mul, (hP_proj v s).isIdempotentElem.eq])
      isSelfAdjoint := Subtype.ext (by
        change ContinuousLinearMap.adjoint (toCLM (P v s)) = toCLM (P v s)
        apply ContinuousLinearMap.ext; intro x
        apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪x, (Matrix.toLpLin 2 2 (P v s)) y⟫_ℂ = ⟪(Matrix.toLpLin 2 2 (P v s)) x, y⟫_ℂ
        rw [PiLp.inner_apply, PiLp.inner_apply]
        have hmulVec : ∀ (w : Fin d → ℂ) (i : Fin d),
            (WithLp.toLp 2 (P v s *ᵥ w)).ofLp i = ∑ j : Fin d, P v s i j * w j :=
          fun _ _ ↦ rfl
        simp only [Matrix.toLpLin_apply, hmulVec, RCLike.inner_apply,
          map_sum, map_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hherm : star (P v s j i) = P v s i j :=
          congrFun (congrFun (hP_proj v s).isHermitian i) j
        simp only [starRingEnd_apply] at hherm ⊢
        rw [← hherm, star_star]
        ring) }
  have hcoe_sum :
      ∀ (S : Finset (Fin c)) (f : Fin c → M),
        ((∑ s ∈ S, f s : M) : H →L[ℂ] H) = ∑ s ∈ S, (f s : H →L[ℂ] H) := by
    intro S f; induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih => simp [Finset.sum_insert ha, ih]
  have hP_op_sum : ∀ v, ∑ s : Fin c, P_op v s = 1 := by
    intro v; apply Subtype.ext; rw [hcoe_sum]
    apply ContinuousLinearMap.ext; intro x
    have hsum_lin :
        (∑ s : Fin c, toCLM (P v s)) x =
          (Matrix.toEuclideanLin (∑ s : Fin c, P v s)) x := by
      rw [sum_apply, map_sum, LinearMap.sum_apply]; rfl
    change (∑ s : Fin c, toCLM (P v s)) x = x
    rw [hsum_lin, hP_sum v]; simp
  have hP_op_orth : ∀ v w s, v ≠ w → G.edist v w ≤ k → P_op v s * P_op w s = 0 := by
    intro v w s hvw hed; apply Subtype.ext
    change toCLM (P v s) * toCLM (P w s) = 0
    rw [← htoCLM_mul, hP_orth v w s hvw hed]
    apply ContinuousLinearMap.ext; intro x; simp [toCLM]
  rw [G.quantumDistChromaticNumber_def]
  exact firstInertial_le_tracialQuantumDistChromaticNumber M
    (isTracialState_matrixNormalizedTraceTop d) G hp hP_op_proj hP_op_sum hP_op_orth

/-- **Theorem 2**:
for every nonempty finite simple graph `G`, distance threshold `k`, and real polynomial `p` of
degree at most `k`,
`(Fintype.card V : ℝ) / (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤
  ((G.graphPower k).chromaticNumber.toNat : ℝ)`. -/
theorem firstInertial_le_distChromaticNumber
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    (Fintype.card V : ℝ) /
        (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) :=
  (firstInertial_le_quantumDistChromaticNumber G hp).trans
    (Nat.cast_le.mpr (G.quantumDistChromaticNumber_le_distChromaticNumber k))

/-- **Distance-`1` quantum first inertial bound (`[acf2019, Theorem 3.1]`)**:
specializing Theorem 10 to `k = 1` and `p = X` gives
`|V| / min(n⁺ + n⁰, n⁻ + n⁰) ≤ χ_q(G)`. -/
theorem firstInertial_k_one_le_quantumChromaticNumber
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) /
        (min #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i}
          #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≤ 0} : ℝ) ≤
      (G.quantumChromaticNumber : ℝ) := by
  have h := firstInertial_le_quantumDistChromaticNumber G (k := 1) (p := Polynomial.X) (by simp)
  simpa [SimpleGraph.quantumDistChromaticNumber_one, inertialUpperCount_X,
    inertialLowerCount_X] using h

/-- **Distance-`1` classical first inertial bound (`[acf2019, Theorem 3.1]`)**:
specializing Theorem 2 to `k = 1` and `p = X` gives
`|V| / min(n⁺ + n⁰, n⁻ + n⁰) ≤ χ(G)`. -/
theorem firstInertial_k_one_le_chromaticNumber
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) /
        (min #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i}
          #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≤ 0} : ℝ) ≤
      (G.chromaticNumber.toNat : ℝ) :=
  (firstInertial_k_one_le_quantumChromaticNumber G).trans
    (Nat.cast_le.mpr G.quantumChromaticNumber_le_chromaticNumber_toNat)

end QuantumAndClassicalFirstInertial

/-! ### 3. Sharpness and Joint Non-Vacuity Witnesses on `cycleGraph 6` -/

section Witnesses

private def cycleSixEig (k : ℕ) : ℝ :=
  if k = 0 then 2 else if k ≤ 2 then 1 else if k ≤ 4 then -1 else -2

private lemma cycleGraph_six_fourier_eval (k : Fin 6) :
    2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq 6 k : ℝ) / ((6 : ℕ) : ℝ)) =
      (if k.val = 0 then 2 else if k.val = 1 ∨ k.val = 5 then 1
        else if k.val = 2 ∨ k.val = 4 then -1 else -2) := by
  have hcast6 : ((6 : ℕ) : ℝ) = (6 : ℝ) := by norm_num
  have hcos1 : 2 * Real.cos (2 * Real.pi / (6 : ℝ)) = 1 := by
    rw [show 2 * Real.pi / (6 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num
  have hcos2 : 2 * Real.cos (2 * Real.pi * 2 / (6 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * 2 / (6 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  rw [hcast6]
  fin_cases k
  · simp [SimpleGraph.cycleFourierFreq_apply]
  · simp only [SimpleGraph.cycleFourierFreq_apply]; norm_num [hcos1]
  · simp only [SimpleGraph.cycleFourierFreq_apply]; norm_num [hcos2]
  · simp only [SimpleGraph.cycleFourierFreq_apply]; norm_num
    rw [show 2 * Real.pi * 3 / (6 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  · simp only [SimpleGraph.cycleFourierFreq_apply]; norm_num [hcos2]
  · simp only [SimpleGraph.cycleFourierFreq_apply]; norm_num [hcos1]

private lemma adjEigenvalues_cycleGraph_six_eq :
    (SimpleGraph.cycleGraph 6).adjEigenvalues =
      fun k : Fin (Fintype.card (Fin 6)) ↦ cycleSixEig k.val := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := (SimpleGraph.cycleGraph 6).adjMatrix ℝ
  let lam : Fin 6 → ℝ := fun k ↦
    if k.val = 0 then 2 else if k.val = 1 ∨ k.val = 5 then 1
      else if k.val = 2 ∨ k.val = 4 then -1 else -2
  let lamSort : Fin (Fintype.card (Fin 6)) → ℝ := fun k ↦ cycleSixEig k.val
  let B := SimpleGraph.cycleFourierBasis 6
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin 6)) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis T = A := by
    ext a b; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hT_B : LinearMap.toMatrix B.toBasis B.toBasis T = Matrix.diagonal lam := by
    ext a j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B.repr_apply_apply]
    have hBeig : A *ᵥ ⇑(B j) = lam j • ⇑(B j) := by
      have hv := SimpleGraph.adjMatrix_mulVec_cycleFourierVec (n := 6) (by decide) j
      rw [cycleGraph_six_fourier_eval j] at hv
      have hsc := SimpleGraph.cycleFourierBasis_apply 6 j
      change A *ᵥ ⇑(B j) = lam j • ⇑(B j)
      rw [show B j = (if j.val = 0 ∨ 2 * j.val = 6 then 1 / Real.sqrt ((6 : ℕ) : ℝ)
          else Real.sqrt (2 / ((6 : ℕ) : ℝ))) • SimpleGraph.cycleFourierVec 6 j from hsc]
      change A *ᵥ ((if j.val = 0 ∨ 2 * j.val = 6 then 1 / Real.sqrt ((6 : ℕ) : ℝ)
          else Real.sqrt (2 / ((6 : ℕ) : ℝ))) • ⇑(SimpleGraph.cycleFourierVec 6 j)) = _
      rw [Matrix.mulVec_smul, hv, smul_comm]; rfl
    have hTj : T (B j) = lam j • B j := by
      apply PiLp.ext; intro x; simpa [T, Matrix.toLpLin_apply] using congrFun hBeig x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal a j]
    by_cases hij : a = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin 6, (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal lam).charpoly = T.charpoly := by
      rw [← hT_B, LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
  let σ : Fin 6 ≃ Fin (Fintype.card (Fin 6)) :=
    (Equiv.swap (2 : Fin 6) (5 : Fin 6)).trans
      ((Equiv.swap (3 : Fin 6) (5 : Fin 6)).trans (finCongr (Fintype.card_fin 6).symm))
  have hσ_eq : ∀ k : Fin 6, lam k = lamSort (σ k) := by
    intro k; fin_cases k <;> simp [lam, lamSort, cycleSixEig, σ, Equiv.swap_apply_def]
  have hroots : A.charpoly.roots = Multiset.map lamSort Finset.univ.val := by
    have hprod : A.charpoly =
        ∏ k : Fin (Fintype.card (Fin 6)), (Polynomial.X - Polynomial.C (lamSort k)) := by
      rw [hchar]; exact Fintype.prod_equiv σ _ _ fun k ↦ by rw [hσ_eq k]
    rw [hprod, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone lamSort := by
    intro a b (hab : a.val ≤ b.val)
    dsimp [lamSort, cycleSixEig]; split_ifs <;> first | omega | norm_num
  rw [SimpleGraph.adjEigenvalues_def]
  have hsort :=
    (SimpleGraph.cycleGraph 6).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ lamSort = lamSort from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hanti.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

private lemma card_filter_cycleSixEig (P : ℝ → Prop) [DecidablePred P] (S : Finset (Fin 6))
    (hS : ∀ i : Fin 6, P (cycleSixEig i.val) ↔ i ∈ S) :
    #{i : Fin (Fintype.card (Fin 6)) | P (cycleSixEig i.val)} = S.card := by
  have hset : (Finset.univ.filter fun i : Fin 6 ↦ P (cycleSixEig i.val)) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hS i
  rw [← hset]
  exact Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin 6) i)
    (fun i hi ↦ by simpa using hi) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
    (fun j hj ↦ ⟨Fin.cast (Fintype.card_fin 6).symm j, by simpa using hj, by simp⟩)

/-- **Linear-polynomial witness on `cycleGraph 6` at `k = 1, 2` with `p = Polynomial.X`**:
on `SimpleGraph.cycleGraph 6` (spectrum `2, 1, 1, -1, -1, -2`), `p = X` has `w(X) = W(X) = 0`,
`inertialUpperCount = 3`, `inertialLowerCount = 3`, yielding the bound `6 / 3 = 2 = χ_q(C_6)`
and `2 ≤ χ_{2q}(C_6) = 3`. -/
theorem firstInertial_witness_cycleGraph_six_X :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let p : ℝ[X] := Polynomial.X
    p.natDegree ≤ 2 ∧
      inertialMinDiag G p = 0 ∧
      hoffmanMaxDiag G p = 0 ∧
      inertialUpperCount G p = 3 ∧
      inertialLowerCount G p = 3 ∧
      (Fintype.card (Fin 6) : ℝ) /
          (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) =
        2 ∧
      G.quantumChromaticNumber = 2 ∧
      G.quantumDistChromaticNumber 2 = 3 := by
  intro G p
  have heig : G.adjEigenvalues = fun k : Fin (Fintype.card (Fin 6)) ↦ cycleSixEig k.val :=
    adjEigenvalues_cycleGraph_six_eq
  let S_up : Finset (Fin 6) := {0, 1, 2}
  let S_lo : Finset (Fin 6) := {3, 4, 5}
  have hup : inertialUpperCount G p = 3 := by
    rw [inertialUpperCount_X, heig]
    have hcard := card_filter_cycleSixEig (0 ≤ ·) S_up fun i ↦ by
      dsimp [S_up]
      fin_cases i
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
    simpa [S_up] using hcard
  have hlo : inertialLowerCount G p = 3 := by
    rw [inertialLowerCount_X, heig]
    have hcard := card_filter_cycleSixEig (· ≤ 0) S_lo fun i ↦ by
      dsimp [S_lo]
      fin_cases i
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [cycleSixEig]) (by decide)
    simpa [S_lo] using hcard
  have hratio :
      (Fintype.card (Fin 6) : ℝ) /
          (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) = 2 := by
    rw [hup, hlo, Fintype.card_fin]; norm_num
  exact ⟨by simp [p], inertialMinDiag_X G, hoffmanMaxDiag_X G, hup, hlo, hratio,
    hoffman_sharp_cycleGraph_six.2.2.1, hoffmanRatio_sharp_cycleGraph_six_two.2.2.2.2.2.1⟩

/-- **Exact sharpness and joint non-vacuity witness on `cycleGraph 6` at `k = 2`**:
with `p(x) = x^2 - 2` (`deg p = 2`), every diagonal entry `(A^2 - 2 I)_{uu}` vanishes (`w(p) =
W(p) = 0`), while `p(λ_i)` takes values `2, -1, -1, -1, -1, 2`, so `inertialUpperCount = 2`,
`inertialLowerCount = 4`, `min = 2`, and the first inertial bound achieves exact equality
`6 / 2 = 3 = χ_{2q}(C_6) = χ((C_6)^2)`. -/
theorem firstInertial_sharp_cycleGraph_six_two :
    let G : SimpleGraph (Fin 6) := SimpleGraph.cycleGraph 6
    let p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C 2
    p.natDegree ≤ 2 ∧
      inertialMinDiag G p = 0 ∧
      hoffmanMaxDiag G p = 0 ∧
      inertialUpperCount G p = 2 ∧
      inertialLowerCount G p = 4 ∧
      (Fintype.card (Fin 6) : ℝ) /
          (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) =
        3 ∧
      G.quantumDistChromaticNumber 2 = 3 ∧
      (G.graphPower 2).chromaticNumber.toNat = 3 := by
  intro G p
  have heig : G.adjEigenvalues = fun k : Fin (Fintype.card (Fin 6)) ↦ cycleSixEig k.val :=
    adjEigenvalues_cycleGraph_six_eq
  have hdeg : p.natDegree ≤ 2 := by refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp
  have hdiag : ∀ u : Fin 6, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0 := fun u ↦ by
    have hsq : (G.adjMatrix ℝ ^ 2) u u = 2 := by
      have hreg : G.IsRegularOfDegree 2 := SimpleGraph.isRegularOfDegree_cycleGraph (by decide)
      rw [sq, Matrix.mul_apply]
      have hsum : (∑ w : Fin 6, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u) = (G.degree u : ℝ) := by
        rw [SimpleGraph.degree]
        have hsym : ∀ w : Fin 6, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u =
            if w ∈ G.neighborFinset u then (1 : ℝ) else 0 := fun w ↦ by
          by_cases h : G.Adj u w
          · have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr h
            simp [SimpleGraph.adjMatrix_apply, h, h.symm, hw]
          · have hw : w ∉ G.neighborFinset u := fun hm ↦ h ((G.mem_neighborFinset u w).mp hm)
            simp [SimpleGraph.adjMatrix_apply, h, hw]
        simp_rw [hsym, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsum, hreg u]; norm_num
    simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hsq, sub_self]
  have hwp : inertialMinDiag G p = 0 := by
    refine le_antisymm ?_ ?_
    · simpa [hdiag 0] using inertialMinDiag_le_aeval_adjMatrix_diag G p 0
    · rw [le_inertialMinDiag_iff]; intro u; rw [hdiag u]
  have hWp : hoffmanMaxDiag G p = 0 := by
    refine le_antisymm ?_ ?_
    · rw [hoffmanMaxDiag_le_iff]; intro u; rw [hdiag u]
    · simpa [hdiag 0] using aeval_adjMatrix_diag_le_hoffmanMaxDiag G p 0
  let S_up : Finset (Fin 6) := {0, 5}
  let S_lo : Finset (Fin 6) := {1, 2, 3, 4}
  have hup : inertialUpperCount G p = 2 := by
    rw [inertialUpperCount_def, hwp, heig]
    have hcard := card_filter_cycleSixEig (fun x ↦ 0 ≤ p.eval x) S_up fun i ↦ by
      dsimp [S_up]
      fin_cases i
      · exact iff_of_true (by simp [p, cycleSixEig]; norm_num) (by decide)
      · exact iff_of_false (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [p, cycleSixEig]; norm_num) (by decide)
    simpa [S_up] using hcard
  have hlo : inertialLowerCount G p = 4 := by
    rw [inertialLowerCount_def, hWp, heig]
    have hcard := card_filter_cycleSixEig (fun x ↦ p.eval x ≤ 0) S_lo fun i ↦ by
      dsimp [S_lo]
      fin_cases i
      · exact iff_of_false (by simp [p, cycleSixEig]; norm_num) (by decide)
      · exact iff_of_true (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_true (by simp [p, cycleSixEig]) (by decide)
      · exact iff_of_false (by simp [p, cycleSixEig]; norm_num) (by decide)
    simpa [S_lo] using hcard
  have hratio :
      (Fintype.card (Fin 6) : ℝ) /
          (min (inertialUpperCount G p) (inertialLowerCount G p) : ℝ) = 3 := by
    rw [hup, hlo, Fintype.card_fin]; norm_num
  exact ⟨hdeg, hwp, hWp, hup, hlo, hratio,
    hoffmanRatio_sharp_cycleGraph_six_two.2.2.2.2.2.1,
    hoffmanRatio_sharp_cycleGraph_six_two.2.2.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2503_02367
