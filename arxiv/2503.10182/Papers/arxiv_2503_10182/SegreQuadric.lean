module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2503_10182.Defs
public import Papers.arxiv_2503_10182.ResultantCorank

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Segre Quadric, Rulings, and Bihomogeneous Pullback

This module develops the geometry of the smooth complex quadric
$Q(\mathbb{C}) = \{ [B]_{\mathbb{C}^*} \in \mathbb{C}P^3 \mid \det B = 0 \}$ via the Segre
isomorphism $\mathbb{C}P^1 \times \mathbb{C}P^1 \simeq Q(\mathbb{C})$, classifies projective
lines contained in $Q(\mathbb{C})$ into the two rulings, and relates homogeneous polynomials of
degree $m$ on $\mathrm{Mat}_2(\mathbb{C})$ to bidegree $(m, m)$ forms on
$\mathbb{C}P^1 \times \mathbb{C}P^1$.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix MvPolynomial
open scoped LinearAlgebra.Projectivization

public section

/-! ### Part 1: Projective Lines and the Segre Isomorphism -/

/-- A projective subspace of $\mathbb{P}(\mathrm{Mat}_2(K))$ is a projective line if its
underlying $K$-vector subspace has dimension $2$. -/
def IsProjLine (K : Type*) [Field K] (L : Projectivization.Subspace K (Mat2 K)) : Prop :=
  Module.finrank K L.submodule = 2

/-- Definitional characterization of `IsProjLine`. -/
theorem isProjLine_iff (K : Type*) [Field K] (L : Projectivization.Subspace K (Mat2 K)) :
    IsProjLine K L ↔ Module.finrank K L.submodule = 2 := by
  unfold IsProjLine; rfl

/-- The rank-at-most-$1$ outer product $u v^T \in \mathrm{Mat}_2(\mathbb{C})$. -/
def outerProd (u v : Fin 2 → ℂ) : Mat2 ℂ :=
  Matrix.of fun i j ↦ u i * v j

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (u v : Fin 2 → ℂ) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := by
  unfold outerProd; rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp]
theorem outerProd_apply (u v : Fin 2 → ℂ) (i j : Fin 2) :
    outerProd u v i j = u i * v j := by
  rw [outerProd_def]; rfl

/-- `outerProd` is linear in the left scalar argument. -/
@[simp]
theorem outerProd_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    outerProd (c • u) v = c • outerProd u v := by
  ext i j; simp [mul_assoc]

/-- `outerProd` is linear in the right scalar argument. -/
@[simp]
theorem outerProd_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    outerProd u (c • v) = c • outerProd u v := by
  ext i j; simp; ring

/-- `outerProd` is additive in the left argument. -/
@[simp]
theorem outerProd_add_left (u₁ u₂ v : Fin 2 → ℂ) :
    outerProd (u₁ + u₂) v = outerProd u₁ v + outerProd u₂ v := by
  ext i j; simp [add_mul]

/-- `outerProd` is additive in the right argument. -/
@[simp]
theorem outerProd_add_right (u v₁ v₂ : Fin 2 → ℂ) :
    outerProd u (v₁ + v₂) = outerProd u v₁ + outerProd u v₂ := by
  ext i j; simp [mul_add]

/-- Transposing an outer product swaps the two vectors. -/
@[simp]
theorem outerProd_transpose (u v : Fin 2 → ℂ) :
    (outerProd u v)ᵀ = outerProd v u := by
  ext i j; simp [mul_comm]

/-- Every outer product $u v^T$ has determinant $0$. -/
@[simp]
theorem det_outerProd (u v : Fin 2 → ℂ) : (outerProd u v).det = 0 := by
  simp [Matrix.det_fin_two]; ring

/-- Determinant of a sum of two outer products. -/
theorem det_outerProd_add_outerProd (u₁ v₁ u₂ v₂ : Fin 2 → ℂ) :
    (outerProd u₁ v₁ + outerProd u₂ v₂).det =
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
  simp [Matrix.det_fin_two]; ring

/-- An outer product $u v^T$ vanishes iff $u = 0$ or $v = 0$. -/
@[simp]
theorem outerProd_eq_zero_iff (u v : Fin 2 → ℂ) : outerProd u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
    have hij := congr_arg (fun M : Mat2 ℂ ↦ M i j) h
    simp only [outerProd_apply, Matrix.zero_apply, mul_eq_zero] at hij
    exact hij.elim hi hj
  · rintro (rfl | rfl) <;> ext i j <;> simp

/-- The outer product of two nonzero vectors is nonzero. -/
theorem outerProd_ne_zero {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    outerProd u v ≠ 0 := by
  rw [ne_eq, outerProd_eq_zero_iff]; push Not; exact ⟨hu, hv⟩

/-- Every nonzero singular $2 \times 2$ complex matrix factors as an outer product $u v^T$. -/
theorem exists_outerProd_of_det_zero {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ B = outerProd u v := by
  rw [Matrix.det_fin_two] at hdet
  have hex : ∃ i j : Fin 2, B i j ≠ 0 := by
    by_contra h; push Not at h; exact hB (by ext i j; exact h i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨fun r ↦ B r j, fun s ↦ B i s / B i j, fun hu ↦ hij (congr_fun hu i), fun hv ↦ ?_, ?_⟩
  · have := congr_fun hv j; simp [div_self hij] at this
  · ext r s
    simp only [outerProd_apply]
    rw [← mul_div_assoc, eq_div_iff hij]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    all_goals first | ring1 | linear_combination hdet | linear_combination -hdet

private theorem exists_smul_eq_of_det_two_eq_zero {u₁ u₂ : Fin 2 → ℂ}
    (hu₁ : u₁ ≠ 0) (h : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0) :
    ∃ c : ℂ, u₂ = c • u₁ := by
  by_cases h0 : u₁ 0 = 0
  · have h1 : u₁ 1 ≠ 0 := fun h1 ↦ hu₁ (by ext i; fin_cases i <;> assumption)
    have hu₂0 : u₂ 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    refine ⟨u₂ 1 / u₁ 1, ?_⟩
    ext i; fin_cases i
    · change u₂ 0 = (u₂ 1 / u₁ 1) * u₁ 0; simp [h0, hu₂0]
    · change u₂ 1 = (u₂ 1 / u₁ 1) * u₁ 1; simp [div_mul_cancel₀ _ h1]
  · refine ⟨u₂ 0 / u₁ 0, ?_⟩
    ext i; fin_cases i
    · change u₂ 0 = (u₂ 0 / u₁ 0) * u₁ 0; simp [div_mul_cancel₀ _ h0]
    · change u₂ 1 = (u₂ 0 / u₁ 0) * u₁ 1; field_simp [h0]; linear_combination h

private theorem outerProd_smul_eq_iff {u₁ v₁ u₂ v₂ : Fin 2 → ℂ}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (heq : c • outerProd u₁ v₁ = outerProd u₂ v₂) :
    (∃ a : ℂˣ, (a : ℂ) • u₁ = u₂) ∧ (∃ b : ℂˣ, (b : ℂ) • v₁ = v₂) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu₁
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₁
  have hcol : ∀ r, c * (u₁ r * v₁ j) = u₂ r * v₂ j := fun r ↦ by
    simpa using congr_arg (fun M : Mat2 ℂ ↦ M r j) heq
  have hrow : ∀ s, c * (u₁ i * v₁ s) = u₂ i * v₂ s := fun s ↦ by
    simpa using congr_arg (fun M : Mat2 ℂ ↦ M i s) heq
  have hv₂j : v₂ j ≠ 0 := fun h0 ↦
    mul_ne_zero hc (mul_ne_zero hi hj) (by simpa [h0] using hcol i)
  have hu₂i : u₂ i ≠ 0 := fun h0 ↦
    mul_ne_zero hc (mul_ne_zero hi hj) (by simpa [h0] using hrow j)
  constructor
  · refine ⟨Units.mk0 (c * v₁ j / v₂ j) (div_ne_zero (mul_ne_zero hc hj) hv₂j), ?_⟩
    ext r; simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hv₂j]; linear_combination hcol r
  · refine ⟨Units.mk0 (c * u₁ i / u₂ i) (div_ne_zero (mul_ne_zero hc hi) hu₂i), ?_⟩
    ext s; simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hu₂i]; linear_combination hrow s

/-- The Segre map $\mathbb{C}P^1 \times \mathbb{C}P^1 \to Q(\mathbb{C})$ sending
$([u], [v])$ to $[u v^T]_{\mathbb{C}^*}$. -/
noncomputable def segreMap (p : ℙ ℂ (Fin 2 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) : QuadricC :=
  ⟨Projectivization.mk ℂ (outerProd p.1.rep p.2.rep)
      (outerProd_ne_zero p.1.rep_ne_zero p.2.rep_ne_zero),
    (mem_quadric_mk_iff _).mpr (det_outerProd _ _)⟩

/-- Evaluation of `segreMap` on explicit projective representatives. -/
theorem segreMap_mk {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (segreMap (Projectivization.mk ℂ u hu, Projectivization.mk ℂ v hv)).1 =
      Projectivization.mk ℂ (outerProd u v) (outerProd_ne_zero hu hv) := by
  unfold segreMap; dsimp only
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨b * a, ?_⟩
  rw [← ha, ← hb]
  simp only [Units.smul_def, Units.val_mul, outerProd_smul_left, outerProd_smul_right, smul_smul]

/-- The Segre map $\mathbb{C}P^1 \times \mathbb{C}P^1 \to Q(\mathbb{C})$ is bijective. -/
theorem segreMap_bijective : Function.Bijective segreMap := by
  constructor
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hval := congr_arg Subtype.val h
    unfold segreMap at hval; dsimp only at hval
    rw [Projectivization.mk_eq_mk_iff] at hval
    obtain ⟨c, hc⟩ := hval
    rw [Units.smul_def] at hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      outerProd_smul_eq_iff x₂.rep_ne_zero y₂.rep_ne_zero c.ne_zero hc
    apply Prod.ext
    · rw [← Projectivization.mk_rep x₁, ← Projectivization.mk_rep x₂,
        Projectivization.mk_eq_mk_iff]
      exact ⟨a, by simpa [Units.smul_def] using ha⟩
    · rw [← Projectivization.mk_rep y₁, ← Projectivization.mk_rep y₂,
        Projectivization.mk_eq_mk_iff]
      exact ⟨b, by simpa [Units.smul_def] using hb⟩
  · rintro ⟨q, hq⟩
    obtain ⟨u, v, hu, hv, hrep⟩ :=
      exists_outerProd_of_det_zero q.rep_ne_zero ((mem_quadric_iff q).mp hq)
    refine ⟨(Projectivization.mk ℂ u hu, Projectivization.mk ℂ v hv), Subtype.ext ?_⟩
    rw [segreMap_mk]
    calc
      Projectivization.mk ℂ (outerProd u v) (outerProd_ne_zero hu hv)
          = Projectivization.mk ℂ q.rep q.rep_ne_zero := by
            rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by simp [hrep]⟩
      _ = q := Projectivization.mk_rep q

/-- The Segre isomorphism $\mathbb{C}P^1 \times \mathbb{C}P^1 \simeq Q(\mathbb{C})$. -/
noncomputable def segreEquiv : ℙ ℂ (Fin 2 → ℂ) × ℙ ℂ (Fin 2 → ℂ) ≃ QuadricC :=
  Equiv.ofBijective segreMap segreMap_bijective

/-- Applying `segreEquiv` agrees with `segreMap`. -/
@[simp]
theorem segreEquiv_apply (p : ℙ ℂ (Fin 2 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :
    segreEquiv p = segreMap p := by
  unfold segreEquiv; rfl

/-- Evaluation of `segreEquiv` on explicit projective representatives. -/
theorem segreEquiv_mk {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (segreEquiv (Projectivization.mk ℂ u hu, Projectivization.mk ℂ v hv)).1 =
      Projectivization.mk ℂ (outerProd u v) (outerProd_ne_zero hu hv) := by
  rw [segreEquiv_apply, segreMap_mk]

/-- First ruling line $\{ [u v^T] \mid [v] \in \mathbb{C}P^1 \}$ on $Q(\mathbb{C})$. -/
noncomputable def rulingLine1 (u : ℙ ℂ (Fin 2 → ℂ)) : Set QuadricC :=
  Set.range fun v ↦ segreEquiv (u, v)

/-- Second ruling line $\{ [u v^T] \mid [u] \in \mathbb{C}P^1 \}$ on $Q(\mathbb{C})$. -/
noncomputable def rulingLine2 (v : ℙ ℂ (Fin 2 → ℂ)) : Set QuadricC :=
  Set.range fun u ↦ segreEquiv (u, v)

/-- Definitional unfolding of `rulingLine1`. -/
theorem rulingLine1_def (u : ℙ ℂ (Fin 2 → ℂ)) :
    rulingLine1 u = Set.range fun v ↦ segreEquiv (u, v) := by
  unfold rulingLine1; rfl

/-- Definitional unfolding of `rulingLine2`. -/
theorem rulingLine2_def (v : ℙ ℂ (Fin 2 → ℂ)) :
    rulingLine2 v = Set.range fun u ↦ segreEquiv (u, v) := by
  unfold rulingLine2; rfl

/-- Membership characterization for `rulingLine1`. -/
@[simp]
theorem mem_rulingLine1_iff (u : ℙ ℂ (Fin 2 → ℂ)) (q : QuadricC) :
    q ∈ rulingLine1 u ↔ ∃ v : ℙ ℂ (Fin 2 → ℂ), segreEquiv (u, v) = q := by
  rw [rulingLine1_def, Set.mem_range]

/-- Membership characterization for `rulingLine2`. -/
@[simp]
theorem mem_rulingLine2_iff (v : ℙ ℂ (Fin 2 → ℂ)) (q : QuadricC) :
    q ∈ rulingLine2 v ↔ ∃ u : ℙ ℂ (Fin 2 → ℂ), segreEquiv (u, v) = q := by
  rw [rulingLine2_def, Set.mem_range]

/-- Image of a point under `segreEquiv` lies in `rulingLine1 u` iff its first coordinate is `u`. -/
theorem segreEquiv_mem_rulingLine1_iff (u u' v : ℙ ℂ (Fin 2 → ℂ)) :
    segreEquiv (u', v) ∈ rulingLine1 u ↔ u' = u := by
  rw [mem_rulingLine1_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ (congr_arg Prod.fst (segreEquiv.injective hw)).symm,
    fun h ↦ h ▸ ⟨v, rfl⟩⟩

/-- Image of a point under `segreEquiv` lies in `rulingLine2 v` iff its second coordinate is `v`. -/
theorem segreEquiv_mem_rulingLine2_iff (v u v' : ℙ ℂ (Fin 2 → ℂ)) :
    segreEquiv (u, v') ∈ rulingLine2 v ↔ v' = v := by
  rw [mem_rulingLine2_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ (congr_arg Prod.snd (segreEquiv.injective hw)).symm,
    fun h ↦ h ▸ ⟨u, rfl⟩⟩

private theorem exists_linear_comb_fin2 {w₁ w₂ : Fin 2 → ℂ}
    (hdet : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0) (w : Fin 2 → ℂ) :
    ∃ α β : ℂ, α • w₁ + β • w₂ = w := by
  let d := w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0
  refine ⟨(w 0 * w₂ 1 - w 1 * w₂ 0) / d, (w₁ 0 * w 1 - w₁ 1 * w 0) / d, ?_⟩
  ext i; fin_cases i
  · change ((w 0 * w₂ 1 - w 1 * w₂ 0) / d) * w₁ 0 +
      ((w₁ 0 * w 1 - w₁ 1 * w 0) / d) * w₂ 0 = w 0
    field_simp [d, hdet]; ring
  · change ((w 0 * w₂ 1 - w 1 * w₂ 0) / d) * w₁ 1 +
      ((w₁ 0 * w 1 - w₁ 1 * w 0) / d) * w₂ 1 = w 1
    field_simp [d, hdet]; ring

private theorem mem_subspace_iff_rep_mem (l : Projectivization.Subspace ℂ (Mat2 ℂ)) (x : CP3) :
    x ∈ l ↔ x.rep ∈ l.submodule := by
  rw [Projectivization.Subspace.mem_submodule_iff l x.rep_ne_zero, Projectivization.mk_rep]

/-- Every projective line contained in $Q(\mathbb{C})$ coincides with a line of the first ruling
or a line of the second ruling. -/
theorem line_subset_quadric_eq_ruling (l : Projectivization.Subspace ℂ (Mat2 ℂ))
    (hl : IsProjLine ℂ l) (hsub : (l : Set CP3) ⊆ quadric ℂ) :
    (∃ u : ℙ ℂ (Fin 2 → ℂ), ∀ q : QuadricC, q.1 ∈ l ↔ q ∈ rulingLine1 u) ∨
    (∃ v : ℙ ℂ (Fin 2 → ℂ), ∀ q : QuadricC, q.1 ∈ l ↔ q ∈ rulingLine2 v) := by
  let b : Module.Basis (Fin 2) ℂ l.submodule :=
    Module.finBasisOfFinrankEq ℂ l.submodule ((isProjLine_iff ℂ l).mp hl)
  let A : Mat2 ℂ := (b 0 : Mat2 ℂ)
  let B : Mat2 ℂ := (b 1 : Mat2 ℂ)
  have hli : ∀ α β : ℂ, α • A + β • B = 0 → α = 0 ∧ β = 0 := fun α β h ↦ by
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent ![α, β]
    have hsum : ∑ i : Fin 2, ![α, β] i • b i = 0 := by
      rw [Fin.sum_univ_two]; exact Subtype.ext h
    exact ⟨hlin hsum 0, hlin hsum 1⟩
  have hA_ne : A ≠ 0 := fun h0 ↦ one_ne_zero (hli 1 0 (by simp [h0])).1
  have hB_ne : B ≠ 0 := fun h0 ↦ one_ne_zero (hli 0 1 (by simp [h0])).2
  have hmem_det : ∀ {M : Mat2 ℂ}, M ∈ l.submodule → M.det = 0 := fun {M} hM ↦ by
    by_cases hM0 : M = 0
    · simp [hM0]
    · exact (mem_quadric_mk_iff hM0).mp
        (hsub ((Projectivization.Subspace.mem_submodule_iff l hM0).mp hM))
  have hspan : ∀ M : Mat2 ℂ, M ∈ l.submodule ↔ ∃ α β : ℂ, α • A + β • B = M := fun M ↦ by
    refine ⟨fun hM ↦ ?_, fun ⟨α, β, h⟩ ↦ h ▸ l.submodule.add_mem
      (l.submodule.smul_mem α (b 0).2) (l.submodule.smul_mem β (b 1).2)⟩
    have hrepr := b.sum_repr ⟨M, hM⟩
    rw [Fin.sum_univ_two] at hrepr
    exact ⟨(b.repr ⟨M, hM⟩) 0, (b.repr ⟨M, hM⟩) 1, congr_arg Subtype.val hrepr⟩
  obtain ⟨u₁, v₁, hu₁, hv₁, hA_eq⟩ := exists_outerProd_of_det_zero hA_ne (hmem_det (b 0).2)
  obtain ⟨u₂, v₂, _, _, hB_eq⟩ := exists_outerProd_of_det_zero hB_ne (hmem_det (b 1).2)
  have hdetAB : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
    rw [← det_outerProd_add_outerProd, ← hA_eq, ← hB_eq]
    exact hmem_det (l.submodule.add_mem (b 0).2 (b 1).2)
  rcases mul_eq_zero.mp hdetAB with hu_det | hv_det
  · left
    obtain ⟨c, hc⟩ := exists_smul_eq_of_det_two_eq_zero hu₁ hu_det
    let v₂' : Fin 2 → ℂ := c • v₂
    have hB_eq' : B = outerProd u₁ v₂' := by
      rw [hB_eq, hc, outerProd_smul_left, ← outerProd_smul_right]
    have hv_indep : v₁ 0 * v₂' 1 - v₁ 1 * v₂' 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_det_two_eq_zero hv₁ h0
      exact one_ne_zero
        (hli (-d) 1 (by rw [hA_eq, hB_eq', hd, outerProd_smul_right]; ext i j; simp)).2
    refine ⟨Projectivization.mk ℂ u₁ hu₁, fun q ↦ ?_⟩
    rw [mem_rulingLine1_iff, mem_subspace_iff_rep_mem, hspan]
    constructor
    · rintro ⟨α, β, hcomb⟩
      let v : Fin 2 → ℂ := α • v₁ + β • v₂'
      have hrep_eq : outerProd u₁ v = q.1.rep := by
        rw [← hcomb, hA_eq, hB_eq']; simp [v]
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        rw [hv0] at hrep_eq
        exact q.1.rep_ne_zero (hrep_eq.symm.trans ((outerProd_eq_zero_iff _ _).mpr (Or.inr rfl)))
      refine ⟨Projectivization.mk ℂ v hv_ne, Subtype.ext ?_⟩
      rw [segreEquiv_mk, ← Projectivization.mk_rep q.1, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [hrep_eq]⟩
    · rintro ⟨w, hw⟩
      obtain ⟨α, β, hcomb⟩ := exists_linear_comb_fin2 hv_indep w.rep
      have hmk : q.1 = Projectivization.mk ℂ (outerProd u₁ w.rep)
          (outerProd_ne_zero hu₁ w.rep_ne_zero) := by
        have hseg := segreEquiv_mk hu₁ w.rep_ne_zero
        rw [Projectivization.mk_rep] at hseg
        rw [← hw]
        exact hseg
      have hmem : outerProd u₁ w.rep ∈ l.submodule := by
        rw [hspan]; exact ⟨α, β, by rw [hA_eq, hB_eq', ← hcomb]; simp⟩
      have hql : q.1 ∈ l := by
        rw [hmk, ← Projectivization.Subspace.mem_submodule_iff]; exact hmem
      exact (hspan _).mp ((mem_subspace_iff_rep_mem l q.1).mp hql)
  · right
    obtain ⟨c, hc⟩ := exists_smul_eq_of_det_two_eq_zero hv₁ hv_det
    let u₂' : Fin 2 → ℂ := c • u₂
    have hB_eq' : B = outerProd u₂' v₁ := by
      rw [hB_eq, hc, outerProd_smul_right, ← outerProd_smul_left]
    have hu_indep : u₁ 0 * u₂' 1 - u₁ 1 * u₂' 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨d, hd⟩ := exists_smul_eq_of_det_two_eq_zero hu₁ h0
      exact one_ne_zero
        (hli (-d) 1 (by rw [hA_eq, hB_eq', hd, outerProd_smul_left]; ext i j; simp)).2
    refine ⟨Projectivization.mk ℂ v₁ hv₁, fun q ↦ ?_⟩
    rw [mem_rulingLine2_iff, mem_subspace_iff_rep_mem, hspan]
    constructor
    · rintro ⟨α, β, hcomb⟩
      let u : Fin 2 → ℂ := α • u₁ + β • u₂'
      have hrep_eq : outerProd u v₁ = q.1.rep := by
        rw [← hcomb, hA_eq, hB_eq']; simp [u]
      have hu_ne : u ≠ 0 := fun hu0 ↦ by
        rw [hu0] at hrep_eq
        exact q.1.rep_ne_zero (hrep_eq.symm.trans ((outerProd_eq_zero_iff _ _).mpr (Or.inl rfl)))
      refine ⟨Projectivization.mk ℂ u hu_ne, Subtype.ext ?_⟩
      rw [segreEquiv_mk, ← Projectivization.mk_rep q.1, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by simp [hrep_eq]⟩
    · rintro ⟨w, hw⟩
      obtain ⟨α, β, hcomb⟩ := exists_linear_comb_fin2 hu_indep w.rep
      have hmk : q.1 = Projectivization.mk ℂ (outerProd w.rep v₁)
          (outerProd_ne_zero w.rep_ne_zero hv₁) := by
        have hseg := segreEquiv_mk w.rep_ne_zero hv₁
        rw [Projectivization.mk_rep] at hseg
        rw [← hw]
        exact hseg
      have hmem : outerProd w.rep v₁ ∈ l.submodule := by
        rw [hspan]; exact ⟨α, β, by rw [hA_eq, hB_eq', ← hcomb]; simp⟩
      have hql : q.1 ∈ l := by
        rw [hmk, ← Projectivization.Subspace.mem_submodule_iff]; exact hmem
      exact (hspan _).mp ((mem_subspace_iff_rep_mem l q.1).mp hql)

/-! ### Part 2: Homogeneous Polynomials on $\mathrm{Mat}_2(\mathbb{C})$ & Bihomogeneous Pullback -/

/-- Exponent $4$-tuples of total degree $m$ indexing monomials in the four entries of
$\mathrm{Mat}_2(\mathbb{C})$. -/
abbrev Monom4 (m : ℕ) := { a : Fin 4 → ℕ // a 0 + a 1 + a 2 + a 3 = m }

/-- Scoped `Fintype` instance on `Monom4 m`. -/
scoped instance instFintypeMonom4 (m : ℕ) : Fintype (Monom4 m) :=
  Fintype.ofEquiv
    { a : Fin 4 → Fin (m + 1) // (a 0).1 + (a 1).1 + (a 2).1 + (a 3).1 = m }
    { toFun := fun β ↦ ⟨fun i ↦ (β.1 i).1, β.2⟩
      invFun := fun α ↦ ⟨fun i ↦ ⟨α.1 i, by have := α.2; fin_cases i <;> lia⟩, α.2⟩
      left_inv := fun β ↦ by ext i; rfl
      right_inv := fun α ↦ by ext i; rfl }

/-- The determinant polynomial $x_{00} x_{11} - x_{01} x_{10}$ on $\mathrm{Mat}_2(\mathbb{C})$. -/
noncomputable def detPoly : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)

/-- Definitional unfolding of `detPoly`. -/
theorem detPoly_def :
    detPoly =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
  unfold detPoly; rfl

/-- `detPoly` is homogeneous of degree $2$. -/
theorem isHomogeneous_detPoly : detPoly.IsHomogeneous 2 := by
  rw [detPoly_def]
  exact ((MvPolynomial.isHomogeneous_X ℂ (0, 0)).mul (MvPolynomial.isHomogeneous_X ℂ (1, 1))).sub
    ((MvPolynomial.isHomogeneous_X ℂ (0, 1)).mul (MvPolynomial.isHomogeneous_X ℂ (1, 0)))

/-- Evaluation of a polynomial on $\mathrm{Mat}_2(\mathbb{C})$ at a matrix $A \in \mathrm{Mat}_2(K)$
over any $\mathbb{C}$-algebra $K$. -/
noncomputable def evalMat {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f : MvPolynomial (Fin 2 × Fin 2) ℂ) : K :=
  MvPolynomial.aeval (fun p : Fin 2 × Fin 2 ↦ A p.1 p.2) f

/-- Definitional unfolding of `evalMat`. -/
theorem evalMat_def {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat A f = MvPolynomial.aeval (fun p : Fin 2 × Fin 2 ↦ A p.1 p.2) f := by
  unfold evalMat; rfl

/-- `evalMat` on a scalar constant. -/
@[simp]
theorem evalMat_C {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K) (c : ℂ) :
    evalMat A (MvPolynomial.C c) = algebraMap ℂ K c := by
  rw [evalMat_def, MvPolynomial.aeval_C]

/-- `evalMat` on a coordinate indeterminate. -/
@[simp]
theorem evalMat_X {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K) (p : Fin 2 × Fin 2) :
    evalMat A (MvPolynomial.X p) = A p.1 p.2 := by
  rw [evalMat_def, MvPolynomial.aeval_X]

/-- `evalMat` preserves addition. -/
@[simp]
theorem evalMat_add {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f g : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat A (f + g) = evalMat A f + evalMat A g := by
  rw [evalMat_def, map_add, ← evalMat_def, ← evalMat_def]

/-- `evalMat` preserves subtraction. -/
@[simp]
theorem evalMat_sub {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f g : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat A (f - g) = evalMat A f - evalMat A g := by
  rw [evalMat_def, map_sub, ← evalMat_def, ← evalMat_def]

/-- `evalMat` preserves multiplication. -/
@[simp]
theorem evalMat_mul {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f g : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat A (f * g) = evalMat A f * evalMat A g := by
  rw [evalMat_def, map_mul, ← evalMat_def, ← evalMat_def]

/-- `evalMat` preserves natural powers. -/
@[simp]
theorem evalMat_pow {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K)
    (f : MvPolynomial (Fin 2 × Fin 2) ℂ) (n : ℕ) :
    evalMat A (f ^ n) = (evalMat A f) ^ n := by
  rw [evalMat_def, map_pow, ← evalMat_def]

/-- `evalMat` preserves finite sums. -/
@[simp]
theorem evalMat_sum {K : Type*} [CommRing K] [Algebra ℂ K] {ι : Type*} (A : Mat2 K)
    (s : Finset ι) (f : ι → MvPolynomial (Fin 2 × Fin 2) ℂ) :
    evalMat A (∑ i ∈ s, f i) = ∑ i ∈ s, evalMat A (f i) := by
  rw [evalMat_def, map_sum]; rfl

/-- Evaluating `detPoly` at a $2 \times 2$ matrix yields its determinant. -/
@[simp]
theorem evalMat_detPoly {K : Type*} [CommRing K] [Algebra ℂ K] (A : Mat2 K) :
    evalMat A detPoly = A.det := by
  rw [detPoly_def, evalMat_sub, evalMat_mul, evalMat_mul, evalMat_X, evalMat_X, evalMat_X,
    evalMat_X, Matrix.det_fin_two]

/-- Homogeneous scaling of `evalMat` under scalar multiplication of the matrix. -/
theorem evalMat_smul_of_isHomogeneous {K : Type*} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {f : MvPolynomial (Fin 2 × Fin 2) ℂ} (hf : f.IsHomogeneous m) (t : K) (A : Mat2 K) :
    evalMat (t • A) f = t ^ m * evalMat A f := by
  rw [evalMat_def, evalMat_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  exact hf.eval₂_const_mul (algebraMap ℂ K) (fun p : Fin 2 × Fin 2 ↦ A p.1 p.2) t

/-- Construct a homogeneous degree-$m$ polynomial on $\mathrm{Mat}_2(\mathbb{C})$ from its
coefficient vector `c : Monom4 m → ℂ`. -/
noncomputable def mkHomogPoly (m : ℕ) (c : Monom4 m → ℂ) : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  ∑ α : Monom4 m,
    MvPolynomial.C (c α) * MvPolynomial.X (0, 0) ^ (α.1 0) * MvPolynomial.X (0, 1) ^ (α.1 1) *
      MvPolynomial.X (1, 0) ^ (α.1 2) * MvPolynomial.X (1, 1) ^ (α.1 3)

/-- Definitional unfolding of `mkHomogPoly`. -/
theorem mkHomogPoly_def (m : ℕ) (c : Monom4 m → ℂ) :
    mkHomogPoly m c =
      ∑ α : Monom4 m,
        MvPolynomial.C (c α) * MvPolynomial.X (0, 0) ^ (α.1 0) * MvPolynomial.X (0, 1) ^ (α.1 1) *
          MvPolynomial.X (1, 0) ^ (α.1 2) * MvPolynomial.X (1, 1) ^ (α.1 3) := by
  unfold mkHomogPoly; rfl

/-- `mkHomogPoly m c` is homogeneous of degree `m`. -/
theorem isHomogeneous_mkHomogPoly (m : ℕ) (c : Monom4 m → ℂ) :
    (mkHomogPoly m c).IsHomogeneous m := by
  rw [mkHomogPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
  have hprod :=
    ((((MvPolynomial.isHomogeneous_C (Fin 2 × Fin 2) (c α)).mul
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (0, 0)).pow (α.1 0))).mul
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (0, 1)).pow (α.1 1))).mul
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1, 0)).pow (α.1 2))).mul
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ (1, 1)).pow (α.1 3))
  have hdeg : 0 + α.1 0 + α.1 1 + α.1 2 + α.1 3 = m := by rw [zero_add]; exact α.2
  rwa [hdeg] at hprod

/-- Evaluation of `mkHomogPoly m c` at a complex matrix `A`. -/
theorem evalMat_mkHomogPoly (m : ℕ) (c : Monom4 m → ℂ) (A : Mat2 ℂ) :
    evalMat A (mkHomogPoly m c) =
      ∑ α : Monom4 m,
        c α * A 0 0 ^ (α.1 0) * A 0 1 ^ (α.1 1) * A 1 0 ^ (α.1 2) * A 1 1 ^ (α.1 3) := by
  rw [mkHomogPoly_def, evalMat_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by simp

/-- Pullback of the coefficient vector `c : Monom4 m → ℂ` along the Segre embedding to a
bidegree `(m, m)` form on $\mathbb{C}P^1 \times \mathbb{C}P^1$. -/
def pullbackBihomog (m : ℕ) (c : Monom4 m → ℂ) (i j : Fin (m + 1)) : ℂ :=
  ∑ α : Monom4 m with α.1 0 + α.1 1 = i.1 ∧ α.1 0 + α.1 2 = j.1, c α

/-- Definitional unfolding of `pullbackBihomog`. -/
theorem pullbackBihomog_def (m : ℕ) (c : Monom4 m → ℂ) (i j : Fin (m + 1)) :
    pullbackBihomog m c i j =
      ∑ α : Monom4 m with α.1 0 + α.1 1 = i.1 ∧ α.1 0 + α.1 2 = j.1, c α := by
  unfold pullbackBihomog; rfl

/-- Evaluating `mkHomogPoly m c` on an outer product $u v^T$ equals evaluating the pulled-back
bidegree `(m, m)` form `pullbackBihomog m c` at `(u, v)`. -/
theorem evalMat_outerProd_eq_bihomog (m : ℕ) (c : Monom4 m → ℂ) (u v : Fin 2 → ℂ) :
    evalMat (outerProd u v) (mkHomogPoly m c) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        pullbackBihomog m c i j * u 0 ^ i.1 * u 1 ^ (m - i.1) * v 0 ^ j.1 * v 1 ^ (m - j.1) := by
  rw [evalMat_mkHomogPoly]
  let idx : Monom4 m → Fin (m + 1) × Fin (m + 1) := fun α ↦
    (⟨α.1 0 + α.1 1, by have := α.2; lia⟩, ⟨α.1 0 + α.1 2, by have := α.2; lia⟩)
  have hterm : ∀ α : Monom4 m,
      c α * (outerProd u v 0 0) ^ (α.1 0) * (outerProd u v 0 1) ^ (α.1 1) *
          (outerProd u v 1 0) ^ (α.1 2) * (outerProd u v 1 1) ^ (α.1 3) =
        c α * u 0 ^ (idx α).1.1 * u 1 ^ (m - (idx α).1.1) *
          v 0 ^ (idx α).2.1 * v 1 ^ (m - (idx α).2.1) := fun α ↦ by
    have h1 : m - (idx α).1.1 = α.1 2 + α.1 3 := by dsimp [idx]; have := α.2; lia
    have h2 : m - (idx α).2.1 = α.1 1 + α.1 3 := by dsimp [idx]; have := α.2; lia
    simp only [outerProd_apply, h1, h2, idx, mul_pow, pow_add]; ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (Finset.univ.filter fun α : Monom4 m ↦ idx α = (i, j)) =
      Finset.univ.filter fun α : Monom4 m ↦ α.1 0 + α.1 1 = i.1 ∧ α.1 0 + α.1 2 = j.1 := by
    ext α; simp [idx, Prod.ext_iff, Fin.ext_iff]
  rw [hfilt, pullbackBihomog_def]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα' := (Finset.mem_filter.mp hα).2
  change _ = c α * u 0 ^ i.1 * u 1 ^ (m - i.1) * v 0 ^ j.1 * v 1 ^ (m - j.1)
  rw [show (idx α).1.1 = i.1 from hα'.1, show (idx α).2.1 = j.1 from hα'.2]

/-- Canonical monomial in `Monom4 m` realizing the bidegree `(i, j)`. -/
def canonMonom (m : ℕ) (i j : Fin (m + 1)) : Monom4 m :=
  if h : i.1 ≤ j.1 then
    ⟨![i.1, 0, j.1 - i.1, m - j.1], by have := i.2; have := j.2; simp; lia⟩
  else
    ⟨![j.1, i.1 - j.1, 0, m - i.1], by have := i.2; have := j.2; simp; lia⟩

/-- The `u₀`-degree of `canonMonom m i j` is `i`. -/
@[simp]
theorem canonMonom_deg_u (m : ℕ) (i j : Fin (m + 1)) :
    (canonMonom m i j).1 0 + (canonMonom m i j).1 1 = i.1 := by
  unfold canonMonom
  split_ifs with h
  · simp
  · simp; lia

/-- The `v₀`-degree of `canonMonom m i j` is `j`. -/
@[simp]
theorem canonMonom_deg_v (m : ℕ) (i j : Fin (m + 1)) :
    (canonMonom m i j).1 0 + (canonMonom m i j).1 2 = j.1 := by
  unfold canonMonom
  split_ifs with h
  · simp [h]
  · simp

/-- `canonMonom m` is injective on pairs `(i, j)`. -/
theorem canonMonom_injective (m : ℕ) :
    Function.Injective (fun p : Fin (m + 1) × Fin (m + 1) ↦ canonMonom m p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp only at h
  exact Prod.ext
    (Fin.ext (by rw [← canonMonom_deg_u m i₁ j₁, h, canonMonom_deg_u]))
    (Fin.ext (by rw [← canonMonom_deg_v m i₁ j₁, h, canonMonom_deg_v]))

/-- Explicit right inverse of `pullbackBihomog m`. -/
def pullbackBihomogSection (m : ℕ) (G : Fin (m + 1) → Fin (m + 1) → ℂ) (α : Monom4 m) : ℂ :=
  let i : Fin (m + 1) := ⟨α.1 0 + α.1 1, by have := α.2; lia⟩
  let j : Fin (m + 1) := ⟨α.1 0 + α.1 2, by have := α.2; lia⟩
  if α = canonMonom m i j then G i j else 0

/-- `pullbackBihomogSection m` is a right inverse to `pullbackBihomog m`. -/
theorem pullbackBihomog_section (m : ℕ) (G : Fin (m + 1) → Fin (m + 1) → ℂ) :
    pullbackBihomog m (pullbackBihomogSection m G) = G := by
  ext i j
  rw [pullbackBihomog_def, Finset.sum_eq_single (canonMonom m i j)]
  · unfold pullbackBihomogSection; simp
  · intro α hα hne
    have hα' := (Finset.mem_filter.mp hα).2
    unfold pullbackBihomogSection
    have hi : (⟨α.1 0 + α.1 1, by have := α.2; lia⟩ : Fin (m + 1)) = i := Fin.ext hα'.1
    have hj : (⟨α.1 0 + α.1 2, by have := α.2; lia⟩ : Fin (m + 1)) = j := Fin.ext hα'.2
    simp [hi, hj, hne]
  · intro hnot; exact (hnot (by simp)).elim

/-- Every bidegree `(m, m)` form on $\mathbb{C}P^1 \times \mathbb{C}P^1$ is the Segre pullback
of some homogeneous degree-$m$ polynomial on $\mathrm{Mat}_2(\mathbb{C})$. -/
theorem pullbackBihomog_surjective (m : ℕ) : Function.Surjective (pullbackBihomog m) :=
  fun G ↦ ⟨pullbackBihomogSection m G, pullbackBihomog_section m G⟩

/-- Universal linear forms in the coefficient variables `Monom4 m` computing `pullbackBihomog`. -/
noncomputable def pullbackBihomogMv (m : ℕ) (i j : Fin (m + 1)) :
    MvPolynomial (Monom4 m) ℂ :=
  ∑ α : Monom4 m with α.1 0 + α.1 1 = i.1 ∧ α.1 0 + α.1 2 = j.1, MvPolynomial.X α

/-- Definitional unfolding of `pullbackBihomogMv`. -/
theorem pullbackBihomogMv_def (m : ℕ) (i j : Fin (m + 1)) :
    pullbackBihomogMv m i j =
      ∑ α : Monom4 m with α.1 0 + α.1 1 = i.1 ∧ α.1 0 + α.1 2 = j.1, MvPolynomial.X α := by
  unfold pullbackBihomogMv; rfl

/-- Evaluating `pullbackBihomogMv` at a coefficient vector `c` recovers `pullbackBihomog`. -/
@[simp]
theorem aeval_pullbackBihomogMv (m : ℕ) (c : Monom4 m → ℂ) (i j : Fin (m + 1)) :
    MvPolynomial.aeval c (pullbackBihomogMv m i j) = pullbackBihomog m c i j := by
  rw [pullbackBihomogMv_def, pullbackBihomog_def, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by simp

/-- A complex binary form that vanishes on all of $\mathbb{C}^2$ is identically zero. -/
theorem binForm_eq_zero_of_eval_eq_zero {d : ℕ} {H : Fin (d + 1) → ℂ}
    (h : ∀ v₀ v₁ : ℂ, binFormEval H v₀ v₁ = 0) : H = 0 := by
  rw [← toPoly_eq_zero_iff]
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero, ← binFormEval_one]
  exact h t 1

/-- A complex bihomogeneous form that vanishes on all of $\mathbb{C}^2 \times \mathbb{C}^2$
has all coefficients equal to zero. -/
theorem bihomog_eq_zero_of_eval_eq_zero {m d : ℕ} {G : Fin (m + 1) → Fin (d + 1) → ℂ}
    (h : ∀ u v : Fin 2 → ℂ,
      ∑ i : Fin (m + 1), ∑ j : Fin (d + 1),
        G i j * u 0 ^ i.1 * u 1 ^ (m - i.1) * v 0 ^ j.1 * v 1 ^ (d - j.1) = 0) :
    G = 0 := by
  have hcol : ∀ u₀ u₁ : ℂ, ∀ j : Fin (d + 1), binFormEval (fun i ↦ G i j) u₀ u₁ = 0 := by
    intro u₀ u₁
    have hbin : (fun j ↦ binFormEval (fun i ↦ G i j) u₀ u₁) = 0 := by
      apply binForm_eq_zero_of_eval_eq_zero
      intro v₀ v₁
      have hu := h ![u₀, u₁] ![v₀, v₁]
      rw [Finset.sum_comm] at hu
      rw [binFormEval_def]
      convert hu using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [binFormEval_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congr_fun hbin
  ext i j
  exact congr_fun (binForm_eq_zero_of_eval_eq_zero fun u₀ u₁ ↦ hcol u₀ u₁ j) i

/-- If the Segre pullback `pullbackBihomog m c` is nonzero, then `detPoly` does not divide
`mkHomogPoly m c`. -/
theorem not_detPoly_dvd_of_pullbackBihomog_ne_zero {m : ℕ} {c : Monom4 m → ℂ}
    (h : pullbackBihomog m c ≠ 0) : ¬ (detPoly ∣ mkHomogPoly m c) := by
  rintro ⟨q, hq⟩
  apply h
  apply bihomog_eq_zero_of_eval_eq_zero
  intro u v
  rw [← evalMat_outerProd_eq_bihomog, hq, evalMat_mul, evalMat_detPoly, det_outerProd, zero_mul]

/-- Transpose (swapping the two $\mathbb{C}P^1$ factors) of a bidegree `(m, d)` form. -/
def transposeBihomog {R : Type*} {m d : ℕ} (G : Fin (m + 1) → Fin (d + 1) → R) :
    Fin (d + 1) → Fin (m + 1) → R :=
  fun j i ↦ G i j

/-- Definitional evaluation of `transposeBihomog`. -/
@[simp]
theorem transposeBihomog_apply {R : Type*} {m d : ℕ} (G : Fin (m + 1) → Fin (d + 1) → R)
    (j : Fin (d + 1)) (i : Fin (m + 1)) :
    transposeBihomog G j i = G i j := by
  unfold transposeBihomog; rfl

/-- `transposeBihomog` is an involution. -/
@[simp]
theorem transposeBihomog_transposeBihomog {R : Type*} {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    transposeBihomog (transposeBihomog G) = G := by
  ext i j; simp

/-- Swapping the off-diagonal exponents `a₀₁ ↔ a₁₀` of a `Monom4 m` exponent tuple. -/
def swapMonom4 {m : ℕ} (α : Monom4 m) : Monom4 m :=
  ⟨![α.1 0, α.1 2, α.1 1, α.1 3], by have := α.2; simp; lia⟩

/-- `swapMonom4` is an involution. -/
@[simp]
theorem swapMonom4_swapMonom4 {m : ℕ} (α : Monom4 m) :
    swapMonom4 (swapMonom4 α) = α := by
  ext i; fin_cases i <;> simp [swapMonom4]

/-- Composing a coefficient vector with `swapMonom4` transposes its Segre pullback. -/
theorem pullbackBihomog_comp_swapMonom4 (m : ℕ) (c : Monom4 m → ℂ) :
    pullbackBihomog m (c ∘ swapMonom4) = transposeBihomog (pullbackBihomog m c) := by
  ext j i
  rw [transposeBihomog_apply, pullbackBihomog_def, pullbackBihomog_def]
  refine Finset.sum_bij (fun α _ ↦ swapMonom4 α) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro α hα
    have hα' := (Finset.mem_filter.mp hα).2
    simpa [swapMonom4] using And.intro hα'.2 hα'.1
  · intro _ _ _ _ h; simpa using congr_arg swapMonom4 h
  · intro β hβ
    have hβ' := (Finset.mem_filter.mp hβ).2
    exact ⟨swapMonom4 β, by simpa [swapMonom4] using And.intro hβ'.2 hβ'.1,
      swapMonom4_swapMonom4 β⟩

/-- Evaluating `mkHomogPoly m c` along the first ruling `rulingLine1 [u]` expresses it as a binary
form in `v` whose coefficients are obtained from `transposeBihomog (pullbackBihomog m c)`. -/
theorem evalMat_outerProd_eq_binFormEval_ruling1 (m : ℕ) (c : Monom4 m → ℂ) (u v : Fin 2 → ℂ) :
    evalMat (outerProd u v) (mkHomogPoly m c) =
      binFormEval (fun j ↦ binFormEval (transposeBihomog (pullbackBihomog m c) j) (u 0) (u 1))
        (v 0) (v 1) := by
  rw [evalMat_outerProd_eq_bihomog, Finset.sum_comm, binFormEval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [binFormEval_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transposeBihomog_apply]

/-- Evaluating `mkHomogPoly m c` along the second ruling `rulingLine2 [v]` expresses it as a binary
form in `u` whose coefficients are obtained from `pullbackBihomog m c`. -/
theorem evalMat_outerProd_eq_binFormEval_ruling2 (m : ℕ) (c : Monom4 m → ℂ) (u v : Fin 2 → ℂ) :
    evalMat (outerProd u v) (mkHomogPoly m c) =
      binFormEval (fun i ↦ binFormEval (pullbackBihomog m c i) (v 0) (v 1)) (u 0) (u 1) := by
  rw [evalMat_outerProd_eq_bihomog, binFormEval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [binFormEval_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Vanishing of a homogeneous polynomial at `segreEquiv ([u], [v])` is equivalent to vanishing
at `outerProd u v`. -/
theorem evalMat_segreEquiv_eq_zero_iff {m : ℕ} {f : MvPolynomial (Fin 2 × Fin 2) ℂ}
    (hf : f.IsHomogeneous m) {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    evalMat (segreEquiv (Projectivization.mk ℂ u hu, Projectivization.mk ℂ v hv)).1.rep f = 0 ↔
      evalMat (outerProd u v) f = 0 := by
  have hmk := segreEquiv_mk hu hv
  obtain ⟨a, ha⟩ :=
    Projectivization.exists_smul_eq_mk_rep ℂ (outerProd u v) (outerProd_ne_zero hu hv)
  rw [← hmk] at ha
  rw [← ha, Units.smul_def, evalMat_smul_of_isHomogeneous hf, mul_eq_zero,
    or_iff_right (pow_ne_zero m a.ne_zero)]

private theorem binForm_eq_zero_of_ne_zero_eval_eq_zero {d : ℕ} {H : Fin (d + 1) → ℂ}
    (h : ∀ v : Fin 2 → ℂ, v ≠ 0 → binFormEval H (v 0) (v 1) = 0) : H = 0 := by
  rw [← toPoly_eq_zero_iff]
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero, ← binFormEval_one]
  exact h ![t, 1] (fun ht ↦ one_ne_zero (congr_fun ht 1))

/-- A homogeneous degree-$m$ polynomial vanishes on a first-ruling line `rulingLine1 [u]` iff all
$m + 1$ binary forms `transposeBihomog (pullbackBihomog m c) j` vanish at `u`. -/
theorem rulingLine1_vanish_iff (m : ℕ) (c : Monom4 m → ℂ) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    (∀ q ∈ rulingLine1 (Projectivization.mk ℂ u hu), evalMat q.1.rep (mkHomogPoly m c) = 0) ↔
      ∀ j : Fin (m + 1),
        binFormEval (transposeBihomog (pullbackBihomog m c) j) (u 0) (u 1) = 0 := by
  constructor
  · intro h
    have hbin :
        (fun j ↦ binFormEval (transposeBihomog (pullbackBihomog m c) j) (u 0) (u 1)) = 0 := by
      apply binForm_eq_zero_of_ne_zero_eval_eq_zero
      intro v hv
      rw [← evalMat_outerProd_eq_binFormEval_ruling1,
        ← evalMat_segreEquiv_eq_zero_iff (isHomogeneous_mkHomogPoly m c) hu hv]
      exact h _ (by simp)
    exact congr_fun hbin
  · intro h q hq
    obtain ⟨w, rfl⟩ := (mem_rulingLine1_iff _ _).mp hq
    conv_lhs => rw [← Projectivization.mk_rep w]
    rw [evalMat_segreEquiv_eq_zero_iff (isHomogeneous_mkHomogPoly m c) hu w.rep_ne_zero,
      evalMat_outerProd_eq_binFormEval_ruling1, binFormEval_def]
    simp [h]

/-- A homogeneous degree-$m$ polynomial vanishes on a second-ruling line `rulingLine2 [v]` iff all
$m + 1$ binary forms `pullbackBihomog m c i` vanish at `v`. -/
theorem rulingLine2_vanish_iff (m : ℕ) (c : Monom4 m → ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (∀ q ∈ rulingLine2 (Projectivization.mk ℂ v hv), evalMat q.1.rep (mkHomogPoly m c) = 0) ↔
      ∀ i : Fin (m + 1), binFormEval (pullbackBihomog m c i) (v 0) (v 1) = 0 := by
  constructor
  · intro h
    have hbin : (fun i ↦ binFormEval (pullbackBihomog m c i) (v 0) (v 1)) = 0 := by
      apply binForm_eq_zero_of_ne_zero_eval_eq_zero
      intro u hu
      rw [← evalMat_outerProd_eq_binFormEval_ruling2,
        ← evalMat_segreEquiv_eq_zero_iff (isHomogeneous_mkHomogPoly m c) hu hv]
      exact h _ (by simp)
    exact congr_fun hbin
  · intro h q hq
    obtain ⟨w, rfl⟩ := (mem_rulingLine2_iff _ _).mp hq
    conv_lhs => rw [← Projectivization.mk_rep w]
    rw [evalMat_segreEquiv_eq_zero_iff (isHomogeneous_mkHomogPoly m c) w.rep_ne_zero hv,
      evalMat_outerProd_eq_binFormEval_ruling2, binFormEval_def]
    simp [h]

end

end Papers.arxiv_2503_10182
