module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.Laplacian
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Powers–Reznick Dilation Theorem (`arXiv:2502.03288`, Theorem 2)

This module proves Theorem 2 (Powers–Reznick 2021): for any affinely independent finite set
$\mathcal{A} \subset (2\mathbb{Z})^d$ and any integer $k \ge \max\{2, |\mathcal{A}| - 2\}$,
there exists a reduced even-children $(k\mathcal{A})$-mediated graph whose vertex set is
$\mathrm{conv}(k\mathcal{A}) \cap \mathbb{Z}^d$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-- If a rational point $v \in \mathbb{Q}^d$ is an affine combination over $\mathbb{R}$ of
$\mathbb{R}$-affinely independent rational points $p_i \in \mathbb{Q}^d$, then the real
barycentric coordinates $w_i$ are all rational. -/
private theorem affIndep_rat_barycentric {d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → (Fin d → ℚ))
    (haff : AffineIndependent ℝ (fun i => fun j => (p i j : ℝ)))
    (v : Fin d → ℚ) (w : ι → ℝ) (hw1 : ∑ i, w i = 1)
    (hwv : ∑ i, w i • (fun j => (p i j : ℝ)) = fun j => (v j : ℝ)) :
    ∀ i, ∃ q : ℚ, w i = (q : ℝ) := by
  classical
  intro i_target
  let i₀ := i_target
  let J := { i : ι // i ≠ i₀ }
  let L_Q : (J → ℚ) →ₗ[ℚ] (Fin d → ℚ) := {
    toFun := fun x => ∑ i : J, x i • (p i.1 - p i₀)
    map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul]
  }
  have hker : LinearMap.ker L_Q = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    let xR : ι → ℝ := fun i =>
      if h : i = i₀ then -∑ j : J, (x j : ℝ) else (x ⟨i, h⟩ : ℝ)
    have hxR_sum : ∑ i : ι, xR i = 0 := by
      have hsplit : ∑ i : ι, xR i = xR i₀ + ∑ i ∈ Finset.univ.erase i₀, xR i :=
        (Finset.add_sum_erase Finset.univ xR (Finset.mem_univ i₀)).symm
      rw [hsplit]
      have h1 : xR i₀ = -∑ j : J, (x j : ℝ) := by simp [xR]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, xR i = ∑ j : J, (x j : ℝ) := by
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [xR, (Finset.mem_erase.mp hi).1])
      rw [h1, h2, neg_add_cancel]
    have hxR_vec : ∑ i : ι, xR i • (fun j => (p i j : ℝ)) = 0 := by
      ext k
      have hsplit : ∑ i : ι, xR i * (p i k : ℝ) =
          xR i₀ * (p i₀ k : ℝ) + ∑ i ∈ Finset.univ.erase i₀, xR i * (p i k : ℝ) :=
        (Finset.add_sum_erase Finset.univ (fun i => xR i * (p i k : ℝ))
          (Finset.mem_univ i₀)).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hsplit]
      have h1 : xR i₀ * (p i₀ k : ℝ) = -∑ j : J, (x j : ℝ) * (p i₀ k : ℝ) := by
        simp [xR, neg_mul, Finset.sum_mul]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, xR i * (p i k : ℝ) =
          ∑ j : J, (x j : ℝ) * (p j.1 k : ℝ) := by
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi => by simp [xR, (Finset.mem_erase.mp hi).1])
      rw [h1, h2, neg_add_eq_sub, ← Finset.sum_sub_distrib]
      have hxk := congrFun hx k
      have hcast : ((∑ j : J, x j * (p j.1 k - p i₀ k) : ℚ) : ℝ) = 0 := by
        have hq : ∑ j : J, x j * (p j.1 k - p i₀ k) = 0 := by
          simpa [L_Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using hxk
        exact_mod_cast hq
      push_cast at hcast
      simpa [mul_sub] using hcast
    have hxR_zero : ∀ i : ι, xR i = 0 := by
      have h := haff.eq_of_sum_eq_sum (s := Finset.univ) (w₁ := xR) (w₂ := fun _ => 0)
        (by simpa using hxR_sum) (by simpa using hxR_vec)
      intro i; exact h i (Finset.mem_univ i)
    ext j
    have h0 := hxR_zero j.1
    simp only [xR, j.2, ↓reduceDIte] at h0
    exact Rat.cast_eq_zero.mp h0
  obtain ⟨R_Q, hRL⟩ := LinearMap.exists_leftInverse_of_injective L_Q hker
  let M : J → Fin d → ℚ := fun i j => R_Q (Pi.single j 1) i
  have hR_eval : ∀ (u : Fin d → ℚ) (i : J), R_Q u i = ∑ j : Fin d, M i j * u j := by
    intro u i
    have hu : u = ∑ j : Fin d, u j • Pi.single j (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  have hM_id : ∀ i i' : J,
      ∑ j : Fin d, M i j * (p i'.1 j - p i₀ j) = if i = i' then 1 else 0 := by
    intro i i'
    have h1 := LinearMap.congr_fun hRL (Pi.single i' (1 : ℚ))
    have h2 := congrFun h1 i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at h2
    have hL_single : L_Q (Pi.single i' 1) = p i'.1 - p i₀ := by
      simp [L_Q, Pi.single_apply]
    rw [hL_single, hR_eval] at h2
    simpa [Pi.sub_apply, eq_comm] using h2
  have hw_rat_J : ∀ i : J, w i.1 = ((∑ j : Fin d, M i j * (v j - p i₀ j) : ℚ) : ℝ) := by
    intro i
    have hdiff : ∀ j : Fin d, (v j : ℝ) - (p i₀ j : ℝ) =
        ∑ i' : J, w i'.1 * ((p i'.1 j : ℝ) - (p i₀ j : ℝ)) := by
      intro j
      have hvj := congrFun hwv j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hvj
      rw [← hvj]
      have h1 : (∑ i' : ι, w i' * (p i' j : ℝ)) - (p i₀ j : ℝ) =
          ∑ i' : ι, w i' * ((p i' j : ℝ) - (p i₀ j : ℝ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [sub_self, mul_zero, zero_add]
      exact Finset.sum_bij (fun i' hi' => ⟨i', (Finset.mem_erase.mp hi').1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j' _ => ⟨j'.1, Finset.mem_erase.mpr ⟨j'.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    push_cast
    calc
      w i.1 = ∑ i' : J, w i'.1 * (if i = i' then (1 : ℝ) else 0) := by simp
      _ = ∑ i' : J, w i'.1 * ∑ j : Fin d, (M i j : ℝ) * ((p i'.1 j : ℝ) - (p i₀ j : ℝ)) := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hcast : ((∑ j : Fin d, M i j * (p i'.1 j - p i₀ j) : ℚ) : ℝ) =
            if i = i' then 1 else 0 := by
          rw [hM_id i i']; split_ifs <;> simp
        push_cast at hcast
        rw [hcast]
      _ = ∑ j : Fin d, (M i j : ℝ) *
            ∑ i' : J, w i'.1 * ((p i'.1 j : ℝ) - (p i₀ j : ℝ)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => by ring
      _ = ∑ j : Fin d, (M i j : ℝ) * ((v j : ℝ) - (p i₀ j : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hdiff j]
  refine ⟨1 - ∑ i : J, ∑ j : Fin d, M i j * (v j - p i₀ j), ?_⟩
  have hsplit : w i₀ = 1 - ∑ i : J, w i.1 := by
    have h1 := (Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)).symm
    rw [hw1] at h1
    have h2 : ∑ i ∈ Finset.univ.erase i₀, w i = ∑ i : J, w i.1 :=
      Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    linarith
  rw [hsplit]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using hw_rat_J i

private theorem exists_le_sum_eq {α : Type*} (s : Finset α) (u : α → ℕ)
    (k : ℕ) (hk : k ≤ ∑ a ∈ s, u a) :
    ∃ n : α → ℕ, (∀ a ∈ s, n a ≤ u a) ∧ ∑ a ∈ s, n a = k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hk
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [hk]⟩
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha] at hk
    let n₀ := min k (u a)
    obtain ⟨n', hn'_le, hn'_sum⟩ := ih (k - n₀) (by omega)
    refine ⟨fun x => if x = a then n₀ else n' x, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · simp [n₀]
      · have hne : x ≠ a := fun h => ha (h ▸ hx')
        simp [hne, hn'_le x hx']
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum' : ∑ x ∈ s', (if x = a then n₀ else n' x) = ∑ x ∈ s', n' x :=
        Finset.sum_congr rfl fun x hx =>
          ite_eq_right_iff.mpr fun h => absurd (h ▸ hx) ha
      rw [hsum', hn'_sum]
      omega

/-- Unified construction of an even-lattice midpoint pair `(w₁, w₂)` in `convexHull ℝ (kA)`
from real weights `γ` satisfying `0 ≤ γ ≤ c`, `∑ γ = k`, `∑ γ b ∈ ℤ^d`, and
`∃ a₀ ∈ A, 2 * γ a₀ ≠ c a₀`. -/
private theorem exists_even_midpoint_pair_of_weights {d : ℕ} (A : Finset (Fin d → ℝ))
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (k : ℕ) (hk : 1 ≤ k) (b : (Fin d → ℝ) → (Fin d → ℤ))
    (hb : ∀ a ∈ A, a = 2 • intToReal (b a))
    (v : Fin d → ℝ) (hvInt : v ∈ intLattice d)
    (c γ : (Fin d → ℝ) → ℝ)
    (hc_sum : ∑ a ∈ A, c a = 2 * (k : ℝ))
    (hv_eq : v = ∑ a ∈ A, c a • intToReal (b a))
    (hγ_nonneg : ∀ a ∈ A, 0 ≤ γ a) (hγ_le : ∀ a ∈ A, γ a ≤ c a)
    (hγ_sum : ∑ a ∈ A, γ a = (k : ℝ))
    (hγ_int : ∑ a ∈ A, γ a • intToReal (b a) ∈ intLattice d)
    (hγ_ne : ∃ a₀ ∈ A, 2 * γ a₀ ≠ c a₀) :
    let kA := A.image (fun a => (k : ℝ) • a)
    ∃ w₁ w₂ : Fin d → ℝ,
      w₁ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) ∧
      w₂ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) ∧
      w₁ ∈ evenIntLattice d ∧ w₂ ∈ evenIntLattice d ∧
      w₁ ≠ w₂ ∧ w₁ + w₂ = 2 • v := by
  classical
  intro kA
  let u₁ : Fin d → ℝ := ∑ a ∈ A, γ a • intToReal (b a)
  let w₁ : Fin d → ℝ := 2 • u₁
  let w₂ : Fin d → ℝ := 2 • v - w₁
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hinj : Function.Injective (fun a : Fin d → ℝ => (k : ℝ) • a) :=
    smul_right_injective (Fin d → ℝ) hk_ne
  have hmem_hull : ∀ f : (Fin d → ℝ) → ℝ,
      (∀ a ∈ A, 0 ≤ f a) → (∑ a ∈ A, f a = (k : ℝ)) →
      2 • (∑ a ∈ A, f a • intToReal (b a)) ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) := by
    intro f hf0 hfsum
    rw [Finset.convexHull_eq]
    refine ⟨fun x => f ((k : ℝ)⁻¹ • x) / (k : ℝ), ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨a, ha, rfl⟩
      dsimp only
      rw [inv_smul_smul₀ hk_ne]
      exact div_nonneg (hf0 a ha) hkpos.le
    · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp_rw [inv_smul_smul₀ hk_ne, ← Finset.sum_div, hfsum, div_self hk_ne]
    · have h1 : ∑ x ∈ kA, f ((k : ℝ)⁻¹ • x) / (k : ℝ) = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        simp_rw [inv_smul_smul₀ hk_ne, ← Finset.sum_div, hfsum, div_self hk_ne]
      rw [Finset.centerMass_eq_of_sum_1 _ _ h1, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [id_eq]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inv_smul_smul₀ hk_ne, smul_smul, div_mul_cancel₀ _ hk_ne]
      have ha_eq := hb a ha
      ext j
      have haj := congrFun ha_eq j
      simp only [Pi.smul_apply, smul_eq_mul, two_nsmul] at haj ⊢
      rw [haj]; ring
  have hw₁_hull : w₁ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) :=
    hmem_hull γ hγ_nonneg hγ_sum
  have hw₂_eq_f : w₂ = 2 • ∑ a ∈ A, (c a - γ a) • intToReal (b a) := by
    simp only [w₂, w₁, u₁, hv_eq]
    ext j
    simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    ring
  have hw₂_hull : w₂ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) := by
    rw [hw₂_eq_f]
    exact hmem_hull (fun a => c a - γ a) (fun a ha => sub_nonneg.mpr (hγ_le a ha))
      (by rw [Finset.sum_sub_distrib, hc_sum, hγ_sum]; ring)
  have hw₁_even : w₁ ∈ evenIntLattice d := by
    rw [mem_evenIntLattice_iff]
    intro i
    rcases (mem_intLattice_iff.mp hγ_int) i with ⟨z, hz⟩
    exact ⟨z, by simp [w₁, u₁, hz]⟩
  have hw₂_even : w₂ ∈ evenIntLattice d := by
    rw [mem_evenIntLattice_iff]
    intro i
    rcases (mem_intLattice_iff.mp hvInt) i with ⟨zv, hzv⟩
    rcases (mem_evenIntLattice_iff.mp hw₁_even) i with ⟨zw, hzw⟩
    exact ⟨zv - zw, by simp [w₂, hzv, hzw]; ring⟩
  have hmid : w₁ + w₂ = 2 • v := by
    ext j; simp only [w₂, Pi.add_apply, Pi.sub_apply, two_nsmul]; ring
  have hne : w₁ ≠ w₂ := by
    intro heq
    have hw₁v : w₁ = v := by
      ext j
      have h1 := congrFun hmid j
      have h2 := congrFun heq j
      simp only [Pi.add_apply, two_nsmul] at h1
      linarith
    have hsum_eq : ∑ a : A, (γ a.1 / (k : ℝ)) • a.1 =
        ∑ a : A, (c a.1 / (2 * (k : ℝ))) • a.1 := by
      have hscale : (k : ℝ) • ∑ a ∈ A, (γ a / (k : ℝ)) • a =
          (k : ℝ) • ∑ a ∈ A, (c a / (2 * (k : ℝ))) • a := by
        have hL : (k : ℝ) • ∑ a ∈ A, (γ a / (k : ℝ)) • a = w₁ := by
          rw [Finset.smul_sum]
          simp only [w₁, u₁, Finset.smul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [smul_smul, mul_div_cancel₀ _ hk_ne]
          have ha_eq := hb a ha
          ext j
          have haj := congrFun ha_eq j
          simp only [Pi.smul_apply, smul_eq_mul, two_nsmul] at haj ⊢
          rw [haj]; ring
        have hR : (k : ℝ) • ∑ a ∈ A, (c a / (2 * (k : ℝ))) • a = v := by
          rw [Finset.smul_sum, hv_eq]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [smul_smul]
          have ha_eq := hb a ha
          ext j
          have haj := congrFun ha_eq j
          simp only [Pi.smul_apply, smul_eq_mul, two_nsmul] at haj ⊢
          rw [haj]
          field_simp [hk_ne]
          ring
        rw [hL, hR, hw₁v]
      have hA_eq := smul_right_injective (Fin d → ℝ) hk_ne hscale
      rw [Finset.sum_coe_sort A (fun a => (γ a / (k : ℝ)) • a),
        Finset.sum_coe_sort A (fun a => (c a / (2 * (k : ℝ))) • a)]
      exact hA_eq
    have hcoeff := haff.eq_of_sum_eq_sum (s := Finset.univ)
      (w₁ := fun a : A => γ a.1 / (k : ℝ)) (w₂ := fun a : A => c a.1 / (2 * (k : ℝ)))
      (by
        rw [Finset.sum_coe_sort A (fun a => γ a / (k : ℝ)),
          Finset.sum_coe_sort A (fun a => c a / (2 * (k : ℝ))),
          ← Finset.sum_div, ← Finset.sum_div, hγ_sum, hc_sum, div_self hk_ne,
          div_self (mul_ne_zero two_ne_zero hk_ne)])
      hsum_eq
    rcases hγ_ne with ⟨a₀, ha₀, hne₀⟩
    have h0 := hcoeff ⟨a₀, ha₀⟩ (Finset.mem_univ _)
    apply hne₀
    field_simp [hk_ne] at h0
    linarith
  exact ⟨w₁, w₂, hw₁_hull, hw₂_hull, hw₁_even, hw₂_even, hne, hmid⟩

/-- Induction lemma for Case 2 of Powers–Reznick (when `∑ ⌊c a⌋₊ = k - 1`): iteratively shifts
fractional weights `1 - f` until all coordinates satisfy `0 < α a ≤ f a`. -/
private theorem powers_reznick_case2_induction {d : ℕ} (A : Finset (Fin d → ℝ))
    (b : (Fin d → ℝ) → (Fin d → ℤ)) (f : (Fin d → ℝ) → ℝ)
    (hf_lt : ∀ a ∈ A, f a < 1)
    (hf_sum : ∑ a ∈ A, (1 - f a) = 1)
    (hf_int : ∑ a ∈ A, (1 - f a) • intToReal (b a) ∈ intLattice d) :
    ∀ t : ℕ, 1 ≤ t →
      (∃ α : (Fin d → ℝ) → ℝ,
        (∀ a ∈ A, 0 < α a ∧ α a ≤ f a) ∧
        (∑ a ∈ A, α a = 1) ∧
        (∑ a ∈ A, α a • intToReal (b a) ∈ intLattice d)) ∨
      (∃ α : (Fin d → ℝ) → ℝ,
        (∀ a ∈ A, 0 < α a) ∧
        (∑ a ∈ A, α a = 1) ∧
        (∑ a ∈ A, α a • intToReal (b a) ∈ intLattice d) ∧
        (∀ a ∈ A, ∃ n : ℕ, α a = (t : ℝ) * (1 - f a) - (n : ℝ))) := by
  classical
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    right
    refine ⟨fun a => 1 - f a, fun a ha => by linarith [hf_lt a ha], hf_sum, hf_int,
      fun a _ => ⟨0, by simp⟩⟩
  | succ t _ ih =>
    rcases ih with hleft | ⟨α, hα_pos, hα_sum, hα_int, hα_form⟩
    · exact Or.inl hleft
    · by_cases hle : ∀ a ∈ A, α a ≤ f a
      · exact Or.inl ⟨α, fun a ha => ⟨hα_pos a ha, hle a ha⟩, hα_sum, hα_int⟩
      · push Not at hle
        rcases hle with ⟨a₁, ha₁, hgt⟩
        right
        let α' : (Fin d → ℝ) → ℝ := fun a =>
          α a + (1 - f a) - if a = a₁ then 1 else 0
        refine ⟨α', ?_, ?_, ?_, ?_⟩
        · intro a ha
          simp only [α']
          split_ifs with h
          · subst h; linarith
          · linarith [hα_pos a ha, hf_lt a ha]
        · simp only [α', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ha₁, ↓reduceIte, hα_sum, hf_sum]
          ring
        · rw [mem_intLattice_iff]
          intro i
          rcases (mem_intLattice_iff.mp hα_int) i with ⟨z₁, hz₁⟩
          rcases (mem_intLattice_iff.mp hf_int) i with ⟨z₂, hz₂⟩
          refine ⟨z₁ + z₂ - b a₁ i, ?_⟩
          have hsum_eq : (∑ a ∈ A, α' a • intToReal (b a)) i =
              (∑ a ∈ A, α a • intToReal (b a)) i +
              (∑ a ∈ A, (1 - f a) • intToReal (b a)) i - (b a₁ i : ℝ) := by
            simp only [α', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply,
              sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
              one_mul, zero_mul, Finset.sum_ite_eq', ha₁, ↓reduceIte]
          rw [hsum_eq, hz₁, hz₂]
          push_cast; ring
        · intro a ha
          rcases hα_form a ha with ⟨n, hn⟩
          simp only [α']
          split_ifs with h
          · refine ⟨n + 1, ?_⟩
            rw [hn]; push_cast; ring
          · refine ⟨n, ?_⟩
            rw [hn]; push_cast; ring

/-- Core point-wise midpoint lemma for Powers–Reznick: every lattice point $v \in
(\mathrm{conv}(k\mathcal{A}) \cap \mathbb{Z}^d) \setminus k\mathcal{A}$ is the midpoint of two
distinct even lattice points in $\mathrm{conv}(k\mathcal{A})$. -/
private theorem powers_reznick_point_midpoint {d : ℕ} (A : Finset (Fin d → ℝ))
    (hAeven : (A : Set (Fin d → ℝ)) ⊆ evenIntLattice d)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (k : ℕ) (hk2 : 2 ≤ k) (hkA : A.card ≤ k + 2)
    {v : Fin d → ℝ}
    (hvConv : v ∈ convexHull ℝ ((A.image (fun a => (k : ℝ) • a) : Finset (Fin d → ℝ)) :
      Set (Fin d → ℝ)))
    (hvInt : v ∈ intLattice d)
    (hvNot : v ∉ A.image (fun a => (k : ℝ) • a)) :
    let kA := A.image (fun a => (k : ℝ) • a)
    ∃ w₁ w₂ : Fin d → ℝ,
      w₁ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) ∧
      w₂ ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) ∧
      w₁ ∈ evenIntLattice d ∧ w₂ ∈ evenIntLattice d ∧
      w₁ ≠ w₂ ∧ w₁ + w₂ = 2 • v := by
  classical
  intro kA
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hinj : Function.Injective (fun a : Fin d → ℝ => (k : ℝ) • a) :=
    smul_right_injective (Fin d → ℝ) hk_ne
  have hA_b : ∀ a : Fin d → ℝ, a ∈ A → ∃ z : Fin d → ℤ, a = 2 • intToReal z := by
    intro a ha
    have hev := mem_evenIntLattice_iff.mp (hAeven ha)
    choose z hz using hev
    exact ⟨z, funext fun i => by simp [intToReal_apply, hz i]⟩
  let b : (Fin d → ℝ) → (Fin d → ℤ) := fun a =>
    if h : a ∈ A then Classical.choose (hA_b a h) else 0
  have hb : ∀ a ∈ A, a = 2 • intToReal (b a) := fun a ha => by
    simp only [b, ha, ↓reduceDIte]
    exact Classical.choose_spec (hA_b a ha)
  rw [Finset.convexHull_eq] at hvConv
  rcases hvConv with ⟨w, hw0, hw1, hv_cm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hv_cm
  let lam : (Fin d → ℝ) → ℝ := fun a => w ((k : ℝ) • a)
  have hlam0 : ∀ a ∈ A, 0 ≤ lam a := fun a ha => hw0 _ (mem_image_of_mem _ ha)
  have hlam1 : ∑ a ∈ A, lam a = 1 := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact hw1
  have hv_lam : v = ∑ a ∈ A, lam a • ((k : ℝ) • a) := by
    rw [← hv_cm, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    rfl
  let c : (Fin d → ℝ) → ℝ := fun a => 2 * (k : ℝ) * lam a
  have hc0 : ∀ a ∈ A, 0 ≤ c a := fun a ha => mul_nonneg (by positivity) (hlam0 a ha)
  have hc_sum : ∑ a ∈ A, c a = 2 * (k : ℝ) := by
    simp only [c, ← Finset.mul_sum, hlam1, mul_one]
  have hv_c : v = ∑ a ∈ A, c a • intToReal (b a) := by
    rw [hv_lam]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_eq := hb a ha
    ext j
    have haj := congrFun ha_eq j
    simp only [c, Pi.smul_apply, smul_eq_mul, two_nsmul] at haj ⊢
    rw [haj]; ring
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hlam1
    norm_num at hlam1
  let U : (Fin d → ℝ) → ℕ := fun a => ⌊c a⌋₊
  let f : (Fin d → ℝ) → ℝ := fun a => c a - (U a : ℝ)
  have hf1 : ∀ a ∈ A, f a < 1 := fun a _ => by
    have := Nat.lt_floor_add_one (c a); simp only [f, U]; linarith
  let S : ℕ := ∑ a ∈ A, U a
  have hS_lower : k - 1 ≤ S := by
    have hlt : ∑ a ∈ A, f a < (A.card : ℝ) := by
      have : (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
      rw [this]
      rcases hAne with ⟨a₀, ha₀⟩
      exact Finset.sum_lt_sum (fun a ha => (hf1 a ha).le) ⟨a₀, ha₀, hf1 a₀ ha₀⟩
    have hf_sum : ∑ a ∈ A, f a = 2 * (k : ℝ) - (S : ℝ) := by
      simp only [f, S, Finset.sum_sub_distrib, hc_sum, Nat.cast_sum]
    rw [hf_sum] at hlt
    have hnat : 2 * k < S + A.card := by
      have : ((2 * k : ℕ) : ℝ) < ((S + A.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  by_cases hSk : k ≤ S
  · by_cases hall_even : ∀ a ∈ A, ∃ m : ℕ, c a = 2 * (m : ℝ)
    · have hall_even' : ∀ a : Fin d → ℝ, ∃ m : ℕ, a ∈ A → c a = 2 * (m : ℝ) := fun a => by
        by_cases ha : a ∈ A
        · rcases hall_even a ha with ⟨m, hm⟩
          exact ⟨m, fun _ => hm⟩
        · exact ⟨0, fun h => absurd h ha⟩
      choose m hm using hall_even'
      have hm_sum : ∑ a ∈ A, m a = k := by
        have h2m : 2 * ∑ a ∈ A, (m a : ℝ) = 2 * (k : ℝ) := by
          rw [Finset.mul_sum]
          calc
            ∑ a ∈ A, 2 * (m a : ℝ) = ∑ a ∈ A, c a :=
              Finset.sum_congr rfl fun a ha => (hm a ha).symm
            _ = 2 * (k : ℝ) := hc_sum
        have : ((∑ a ∈ A, m a : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.cast_sum]; linarith
        exact_mod_cast this
      have hm_lt : ∀ a ∈ A, m a < k := by
        intro a ha
        by_contra hge
        have hle : m a ≤ ∑ x ∈ A, m x :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
        have heq : m a = k := by omega
        have hothers : ∀ x ∈ A, x ≠ a → m x = 0 := by
          intro x hx hne
          have hsub : m a + m x ≤ ∑ y ∈ A, m y := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := m) (s := {a, x}) (t := A)
              (by
                intro y hy
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl <;> assumption)
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair hne.symm] at this
            exact this
          omega
        have hv_eq_ka : v = (k : ℝ) • a := by
          rw [hv_c, Finset.sum_eq_single a]
          · rw [hm a ha, heq]
            have ha_eq := hb a ha
            ext j
            have haj := congrFun ha_eq j
            simp only [Pi.smul_apply, smul_eq_mul, two_nsmul] at haj ⊢
            rw [haj]; ring
          · intro x hx hne
            rw [hm x hx, hothers x hx hne]; simp
          · intro h; exact absurd ha h
        exact hvNot (hv_eq_ka ▸ mem_image_of_mem _ ha)
      have hex1 : ∃ a₁ ∈ A, 0 < m a₁ := by
        by_contra h; push Not at h
        have : ∑ a ∈ A, m a = 0 := Finset.sum_eq_zero fun a ha => Nat.le_zero.mp (h a ha)
        omega
      rcases hex1 with ⟨a₁, ha₁, hm₁_pos⟩
      have hex2 : ∃ a₂ ∈ A, a₂ ≠ a₁ ∧ 0 < m a₂ := by
        by_contra h; push Not at h
        have : ∑ a ∈ A, m a = m a₁ := by
          rw [Finset.sum_eq_single a₁]
          · intro x hx hne; exact Nat.le_zero.mp (h x hx hne)
          · intro h'; exact absurd ha₁ h'
        have := hm_lt a₁ ha₁
        omega
      rcases hex2 with ⟨a₂, ha₂, hne12, hm₂_pos⟩
      let n : (Fin d → ℝ) → ℕ := fun a =>
        if a = a₁ then m a₁ + 1 else if a = a₂ then m a₂ - 1 else m a
      refine exists_even_midpoint_pair_of_weights A haff k (by omega) b hb v hvInt c
        (fun a => (n a : ℝ)) hc_sum hv_c (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_
      · intro a ha
        rw [hm a ha]
        simp only [n]
        split_ifs with h1 h2
        · subst h1; exact_mod_cast (by omega : m a + 1 ≤ 2 * m a)
        · subst h2; exact_mod_cast (by omega : m a - 1 ≤ 2 * m a)
        · exact_mod_cast (by omega : m a ≤ 2 * m a)
      · have hn_sum : ∑ a ∈ A, n a = k := by
          have h1 : ∑ a ∈ A, n a + 1 = (∑ a ∈ A, m a) + 1 := by
            have hsplit_n : ∑ a ∈ A, n a = n a₁ + n a₂ + ∑ a ∈ (A.erase a₁).erase a₂, n a := by
              rw [← Finset.add_sum_erase _ _ ha₁,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, ha₂⟩), add_assoc]
            have hsplit_m : ∑ a ∈ A, m a = m a₁ + m a₂ + ∑ a ∈ (A.erase a₁).erase a₂, m a := by
              rw [← Finset.add_sum_erase _ _ ha₁,
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12, ha₂⟩), add_assoc]
            have hrest : ∑ a ∈ (A.erase a₁).erase a₂, n a =
                ∑ a ∈ (A.erase a₁).erase a₂, m a := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have h2 := (Finset.mem_erase.mp ha).1
              have h1' := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              simp [n, h1', h2]
            rw [hsplit_n, hsplit_m, hrest]
            simp only [n, ↓reduceIte, ite_eq_right_iff.mpr fun h => absurd h hne12]
            omega
          omega
        exact_mod_cast hn_sum
      · rw [mem_intLattice_iff]
        intro i
        refine ⟨∑ a ∈ A, (n a : ℤ) * b a i, ?_⟩
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply]
      · refine ⟨a₁, ha₁, ?_⟩
        rw [hm a₁ ha₁]
        simp only [n, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
    · push Not at hall_even
      rcases hall_even with ⟨a₀, ha₀, hne_even⟩
      obtain ⟨n, hn_le, hn_sum⟩ := exists_le_sum_eq A U k hSk
      refine exists_even_midpoint_pair_of_weights A haff k (by omega) b hb v hvInt c
        (fun a => (n a : ℝ)) hc_sum hv_c (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_
      · intro a ha
        have h1 : (n a : ℝ) ≤ (U a : ℝ) := Nat.cast_le.mpr (hn_le a ha)
        exact h1.trans (Nat.floor_le (hc0 a ha))
      · exact_mod_cast hn_sum
      · rw [mem_intLattice_iff]
        intro i
        refine ⟨∑ a ∈ A, (n a : ℤ) * b a i, ?_⟩
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply]
      · exact ⟨a₀, ha₀, fun h => hne_even (n a₀) h.symm⟩
  · have hS_eq : S = k - 1 := by omega
    have hcard_eq : A.card = k + 2 := by
      have hlt : ∑ a ∈ A, f a < (A.card : ℝ) := by
        have : (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
        rw [this]
        rcases hAne with ⟨a₀, ha₀⟩
        exact Finset.sum_lt_sum (fun a ha => (hf1 a ha).le) ⟨a₀, ha₀, hf1 a₀ ha₀⟩
      have hf_sum : ∑ a ∈ A, f a = 2 * (k : ℝ) - (S : ℝ) := by
        simp only [f, S, Finset.sum_sub_distrib, hc_sum, Nat.cast_sum]
      rw [hf_sum] at hlt
      have hnat : 2 * k < S + A.card := by
        have : ((2 * k : ℕ) : ℝ) < ((S + A.card : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have h1mf_sum : ∑ a ∈ A, (1 - f a) = 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hf_sum : ∑ a ∈ A, f a = 2 * (k : ℝ) - (S : ℝ) := by
        simp only [f, S, Finset.sum_sub_distrib, hc_sum, Nat.cast_sum]
      rw [hf_sum, hcard_eq, hS_eq]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hk1]; push_cast; ring
    have h1mf_int : ∑ a ∈ A, (1 - f a) • intToReal (b a) ∈ intLattice d := by
      rw [mem_intLattice_iff]
      intro i
      rcases (mem_intLattice_iff.mp hvInt) i with ⟨zv, hzv⟩
      refine ⟨(∑ a ∈ A, (1 + (U a : ℤ)) * b a i) - zv, ?_⟩
      have h1 : (∑ a ∈ A, (1 - f a) • intToReal (b a)) i =
          (∑ a ∈ A, (1 + (U a : ℝ)) * (b a i : ℝ)) - v i := by
        rw [hv_c]
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [h1, hzv]
      push_cast; rfl
    have hc_rat : ∀ a : A, ∃ q : ℚ, c a.1 = (q : ℝ) := by
      let pQ : A → (Fin d → ℚ) := fun a j => (2 * (k : ℤ) * b a.1 j : ℚ)
      choose zv hzv using mem_intLattice_iff.mp hvInt
      let vQ : Fin d → ℚ := fun j => (zv j : ℚ)
      have haff_k : AffineIndependent ℝ (fun a : A => fun j => (pQ a j : ℝ)) := by
        have hscale : (fun a : A => fun j => (pQ a j : ℝ)) =
            fun a : A => (k : ℝ) • (a : Fin d → ℝ) := by
          ext a j
          have ha_eq := congrFun (hb a.1 a.2) j
          simp only [pQ, two_nsmul, Pi.smul_apply, smul_eq_mul, intToReal_apply] at ha_eq ⊢
          push_cast
          rw [ha_eq]; ring
        rw [hscale]
        rw [affineIndependent_iff] at haff ⊢
        intro s ws hws_sum hws_vsub a ha
        apply haff s ws hws_sum _ a ha
        have hpull : ∑ x ∈ s, ws x • ((k : ℝ) • (x : Fin d → ℝ)) =
            (k : ℝ) • ∑ x ∈ s, ws x • (x : Fin d → ℝ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => smul_comm _ _ _
        rw [hpull] at hws_vsub
        exact smul_right_injective (Fin d → ℝ) hk_ne (by simpa using hws_vsub)
      have hlam_rat := affIndep_rat_barycentric pQ haff_k vQ (fun a : A => lam a.1)
        (by rw [Finset.sum_coe_sort A lam]; exact hlam1)
        (by
          ext j
          have hvj := congrFun hv_c j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply, pQ, vQ, c]
            at hvj ⊢
          rw [Finset.sum_coe_sort A (fun a => lam a * ((2 * (k : ℤ) * b a j : ℚ) : ℝ))]
          push_cast
          rw [← hzv j, hvj]
          refine Finset.sum_congr rfl fun a _ => by ring)
      intro a
      rcases hlam_rat a with ⟨q, hq⟩
      exact ⟨2 * (k : ℚ) * q, by simp only [c, hq]; push_cast; ring⟩
    have h1mf_rat : ∀ a : A, ∃ q : ℚ, 1 - f a.1 = (q : ℝ) := by
      intro a
      rcases hc_rat a with ⟨q, hq⟩
      exact ⟨1 + (U a.1 : ℚ) - q, by simp only [f, hq]; push_cast; ring⟩
    choose qf hqf using h1mf_rat
    let D : ℕ := ∏ a : A, (qf a).den
    have hD_pos : 1 ≤ D := Finset.one_le_prod fun a _ => (qf a).pos
    have hD_mul : ∀ a ∈ A, ∃ r : ℤ, (D : ℝ) * (1 - f a) = (r : ℝ) := by
      intro a ha
      have hdvd : (qf ⟨a, ha⟩).den ∣ D :=
        Finset.dvd_prod_of_mem (fun x : A => (qf x).den) (Finset.mem_univ (⟨a, ha⟩ : A))
      rcases hdvd with ⟨t, ht⟩
      refine ⟨(t : ℤ) * (qf ⟨a, ha⟩).num, ?_⟩
      rw [hqf ⟨a, ha⟩, ht]
      have hden_ne : ((qf ⟨a, ha⟩).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qf ⟨a, ha⟩).den_nz
      have hq_eq : ((qf ⟨a, ha⟩ : ℚ) : ℝ) = ((qf ⟨a, ha⟩).num : ℝ) / ((qf ⟨a, ha⟩).den : ℝ) :=
        Rat.cast_def (qf ⟨a, ha⟩)
      rw [hq_eq]
      push_cast
      field_simp [hden_ne]
    rcases powers_reznick_case2_induction A b f hf1 h1mf_sum h1mf_int D hD_pos with
      ⟨α, hα_bd, hα_sum, hα_int⟩ | ⟨α, hα_pos, hα_sum, _, hα_form⟩
    · have hex_U : ∃ a_star ∈ A, 1 ≤ U a_star := by
        by_contra h; push Not at h
        have : ∑ a ∈ A, U a = 0 := Finset.sum_eq_zero fun a ha => by have := h a ha; omega
        omega
      rcases hex_U with ⟨a_star, ha_star, hU_pos⟩
      refine exists_even_midpoint_pair_of_weights A haff k (by omega) b hb v hvInt c
        (fun a => (U a : ℝ) + α a) hc_sum hv_c ?_ ?_ ?_ ?_ ?_
      · intro a ha; linarith [Nat.cast_nonneg (α := ℝ) (U a), (hα_bd a ha).1]
      · intro a ha; have := (hα_bd a ha).2; simp only [f] at this; linarith
      · rw [Finset.sum_add_distrib, ← Nat.cast_sum, hα_sum]
        have : (S : ℝ) = (k : ℝ) - 1 := by
          rw [hS_eq, Nat.cast_sub (by omega)]; simp
        linarith
      · rw [mem_intLattice_iff]
        intro i
        rcases (mem_intLattice_iff.mp hα_int) i with ⟨zα, hzα⟩
        refine ⟨(∑ a ∈ A, (U a : ℤ) * b a i) + zα, ?_⟩
        have h1 : (∑ a ∈ A, ((U a : ℝ) + α a) • intToReal (b a)) i =
            (∑ a ∈ A, (U a : ℝ) * (b a i : ℝ)) + (∑ a ∈ A, α a • intToReal (b a)) i := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal_apply, add_mul,
            Finset.sum_add_distrib]
        rw [h1, hzα]; push_cast; rfl
      · refine ⟨a_star, ha_star, ?_⟩
        have h1 : (1 : ℝ) ≤ (U a_star : ℝ) := by exact_mod_cast hU_pos
        have h2 : f a_star < 1 := hf1 a_star ha_star
        have h3 : 0 < α a_star := (hα_bd a_star ha_star).1
        simp only [f] at h2
        linarith
    · exfalso
      have hα_ge1 : ∀ a ∈ A, (1 : ℝ) ≤ α a := by
        intro a ha
        rcases hα_form a ha with ⟨n, hn⟩
        rcases hD_mul a ha with ⟨r, hr⟩
        have hint : α a = ((r - (n : ℤ) : ℤ) : ℝ) := by
          rw [hn, hr]; push_cast; rfl
        have hpos_z : (0 : ℤ) < r - (n : ℤ) := by
          have : (0 : ℝ) < ((r - (n : ℤ) : ℤ) : ℝ) := hint ▸ hα_pos a ha
          exact_mod_cast this
        have hge_z : (1 : ℤ) ≤ r - (n : ℤ) := by omega
        rw [hint]
        exact_mod_cast hge_z
      have hsum_ge : (A.card : ℝ) ≤ ∑ a ∈ A, α a := by
        calc
          (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) := by simp
          _ ≤ ∑ a ∈ A, α a := Finset.sum_le_sum hα_ge1
      have h4 : (4 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 4 ≤ A.card)
      linarith

/-- Theorem 2 (Powers–Reznick 2021): If $\mathcal{A} \subset (2\mathbb{Z})^d$ is affinely
independent and $k \ge \max\{2, |\mathcal{A}| - 2\}$, then there exists a reduced even-children
$(k\mathcal{A})$-mediated graph $G$ whose vertex set is $\mathrm{conv}(k\mathcal{A}) \cap
\mathbb{Z}^d$. -/
theorem powers_reznick_dilate {d : ℕ} (A : Finset (Fin d → ℝ))
    (hAeven : (A : Set (Fin d → ℝ)) ⊆ evenIntLattice d)
    (haff : AffineIndependent ℝ (fun a : A => (a : Fin d → ℝ)))
    (k : ℕ) (hk2 : 2 ≤ k) (hkA : A.card ≤ k + 2) :
    ∃ G : GeoDigraph d,
      IsReducedEvenMediatedGraph (A.image (fun a => (k : ℝ) • a)) G ∧
      (G.vertices : Set (Fin d → ℝ)) =
        convexHull ℝ ((A.image (fun a => (k : ℝ) • a) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩
          intLattice d := by
  classical
  let kA := A.image (fun a => (k : ℝ) • a)
  let V : Finset (Fin d → ℝ) := (convexHull_inter_intLattice_finite kA).toFinset
  have hV_mem : ∀ v, v ∈ V ↔ v ∈ convexHull ℝ (kA : Set (Fin d → ℝ)) ∧ v ∈ intLattice d := by
    intro v
    simp [V]
  have hkA_sub_V : kA ⊆ V := by
    intro x hx
    rw [hV_mem]
    refine ⟨subset_convexHull ℝ (kA : Set (Fin d → ℝ)) hx, ?_⟩
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    rw [mem_intLattice_iff]
    intro i
    rcases (mem_evenIntLattice_iff.mp (hAeven ha)) i with ⟨z, hz⟩
    exact ⟨2 * (k : ℤ) * z, by simp [hz]; ring⟩
  have hpair : ∀ v : Fin d → ℝ, v ∈ V \ kA →
      ∃ p : (Fin d → ℝ) × (Fin d → ℝ),
        p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ∈ evenIntLattice d ∧ p.2 ∈ evenIntLattice d ∧
        p.1 ≠ p.2 ∧ p.1 + p.2 = 2 • v := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvV, hvNot⟩
    rcases (hV_mem v).mp hvV with ⟨hvConv, hvInt⟩
    obtain ⟨w₁, w₂, hw₁c, hw₂c, hw₁e, hw₂e, hne, hmid⟩ :=
      powers_reznick_point_midpoint A hAeven haff k hk2 hkA hvConv hvInt hvNot
    exact ⟨(w₁, w₂), (hV_mem w₁).mpr ⟨hw₁c, evenIntLattice_subset_intLattice d hw₁e⟩,
      (hV_mem w₂).mpr ⟨hw₂c, evenIntLattice_subset_intLattice d hw₂e⟩, hw₁e, hw₂e, hne, hmid⟩
  choose pair hpair_spec using hpair
  let G : GeoDigraph d := {
    vertices := V
    digraph := ⟨fun u w => ∃ hu : u ∈ V \ kA, w = (pair u hu).1 ∨ w = (pair u hu).2⟩
    adj_mem := by
      rintro u w ⟨hu, rfl | rfl⟩
      · exact ⟨(mem_sdiff.mp hu).1, (hpair_spec u hu).1⟩
      · exact ⟨(mem_sdiff.mp hu).1, (hpair_spec u hu).2.1⟩
    loopless := by
      rw [Digraph.isLoopless_iff]
      rintro v ⟨hv, h1 | h2⟩
      · have hspec := hpair_spec v hv
        apply hspec.2.2.2.2.1
        ext i
        have hi := congrFun hspec.2.2.2.2.2 i
        have h1i := congrFun h1 i
        simp only [Pi.add_apply, two_nsmul] at hi
        linarith
      · have hspec := hpair_spec v hv
        apply hspec.2.2.2.2.1
        ext i
        have hi := congrFun hspec.2.2.2.2.2 i
        have h2i := congrFun h2 i
        simp only [Pi.add_apply, two_nsmul] at hi
        linarith
  }
  have hout : ∀ v (hv : v ∈ V \ kA), G.outNeighbors v = {(pair v hv).1, (pair v hv).2} := by
    intro v hv
    ext w
    rw [G.mem_outNeighbors_iff]
    simp only [G, mem_insert, mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hv, h⟩⟩
  refine ⟨G, ?_, ?_⟩
  · rw [isReducedEvenMediatedGraph_iff, isReducedMediatedGraph_iff, isMediatedGraph_iff]
    refine ⟨⟨⟨fun v hv => ((hV_mem v).mp hv).2, hkA_sub_V, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro v hv
      rw [hout v hv]
      have hmid := (hpair_spec v hv).2.2.2.2.2
      refine ⟨⟨(pair v hv).1, mem_insert_self _ _⟩, ?_⟩
      intro w hw
      simp only [mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · right
        ext i
        have hi := congrFun hmid i
        simp only [Pi.add_apply, Pi.sub_apply, two_nsmul] at hi ⊢
        linarith
      · left
        ext i
        have hi := congrFun hmid i
        simp only [Pi.add_apply, Pi.sub_apply, two_nsmul] at hi ⊢
        linarith
    · intro v hv
      rw [GeoDigraph.outDeg_def, hout v hv, Finset.card_pair (hpair_spec v hv).2.2.2.2.1]
    · intro a ha
      rw [GeoDigraph.outDeg_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rcases G.mem_outNeighbors_iff.mp hw with ⟨ha', _⟩
      exact (mem_sdiff.mp ha').2 ha
    · intro v hv w hw
      rw [hout v hv, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (hpair_spec v hv).2.2.1
      · exact (hpair_spec v hv).2.2.2.1
  · ext v
    exact hV_mem v

end Papers.arxiv_2502_03288
