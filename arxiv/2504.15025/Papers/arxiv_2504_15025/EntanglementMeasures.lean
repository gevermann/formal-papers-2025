module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15025.LOCCCircuit

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Information-Theoretic and Computational Entanglement Measures (`arXiv:2504.15025`, §§2.1–2.2, 5.2)

This module formalizes:
* `eprState m`: the `m`-EPR-pair maximally entangled state `Φ^{⊗ m}` on `(Fin m → Bool)²`, with
  `E_R(Φ^{⊗ m}) = m`.
* `exists_loccMap_epr_apply_eq`: exact LOCC quantum state teleportation showing every bipartite
  density matrix on `α × β` is prepared with fidelity `1` from `⌈log₂ |β|⌉` EPR pairs.
* Definitions 2.4–2.7 (`main.tex:269–303`): one-shot entanglement cost `E_C^ε`, one-shot
  distillable entanglement `E_D^ε`, asymptotic IID distillable entanglement `E_D^∞`, and the
  repaired asymptotic IID entanglement cost `E_C^∞` (using `sup_{ε ∈ (0, 1]}`), together with the
  counterexample `asymptoticEntanglementCost_inf_counterexample` refuting the literal `inf` typo
  in `main.tex:301`.
* Extremality (`main.tex:307, 743`): `E_D^∞(ρ) ≤ E_R^∞(ρ) ≤ E_C^∞(ρ)`.
* Definitions 2.8–2.11 (`main.tex:322–355`): computational one-shot entanglement cost and
  distillable entanglement (unkeyed and uniform keyed), asymptotic computational IID bounds
  `Ê_D^∞`, `Ê_C^∞` (`main.tex:733–736`), and the relaxation inequality `d - c ≤ E_R^∞(ϕ) - E_R^∞(ψ)`
  (`main.tex:739–743`).
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

section EPRAndTeleportation

/-! ### `m`-EPR state `Φ^{⊗ m}` and exact LOCC state teleportation -/

/-- The `m`-EPR-pair maximally entangled state `Φ^{⊗ m}` on `(Fin m → Bool) × (Fin m → Bool)`. -/
noncomputable def eprState (m : ℕ) :
    Matrix ((Fin m → Bool) × (Fin m → Bool)) ((Fin m → Bool) × (Fin m → Bool)) ℂ :=
  pureState (maxEntangled (Fin m → Bool))

theorem eprState_eq (m : ℕ) : eprState m = pureState (maxEntangled (Fin m → Bool)) := by
  rfl

theorem isDensityMatrix_eprState (m : ℕ) : IsDensityMatrix (eprState m) :=
  isDensityMatrix_pureState (norm_maxEntangled (ι := Fin m → Bool))

theorem relativeEntropyOfEntanglement_eprState (m : ℕ) :
    relativeEntropyOfEntanglement (eprState m) = (m : ℝ) := by
  rw [eprState_eq, relativeEntropyOfEntanglement_maxEntangled]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Real `±1` Pauli sign `(-1)^{⟨v, x⟩}` for `n`-bit vectors `v, x : Fin n → Bool`. -/
private def pauliSign {n : ℕ} (v x : Fin n → Bool) : ℂ :=
  if (Finset.univ.filter fun i : Fin n => v i && x i).card % 2 = 0 then 1 else -1

private theorem pauliSign_mul_self {n : ℕ} (v x : Fin n → Bool) :
    pauliSign v x * pauliSign v x = 1 := by
  simp only [pauliSign]; split_ifs <;> norm_num

private theorem star_pauliSign {n : ℕ} (v x : Fin n → Bool) :
    star (pauliSign v x) = pauliSign v x := by
  simp only [pauliSign]; split_ifs <;> simp

private theorem pauliSign_xor {n : ℕ} (v x y : Fin n → Bool) :
    pauliSign v (fun i => x i ^^ y i) = pauliSign v x * pauliSign v y := by
  have hparity : ∀ s : Finset (Fin n),
      (s.filter fun i => v i && (x i ^^ y i)).card % 2 =
        ((s.filter fun i => v i && x i).card + (s.filter fun i => v i && y i).card) % 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.filter_insert]
      cases hv : v a <;> cases hx : x a <;> cases hy : y a <;>
        simp only [Bool.and_true, Bool.and_false, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)] <;>
        omega
  have h := hparity Finset.univ
  simp only [pauliSign]
  have hmod1 : (Finset.univ.filter fun i => v i && x i).card % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmod2 : (Finset.univ.filter fun i => v i && y i).card % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (Finset.univ.filter fun i => v i && x i).card % 2 = 0 <;>
    by_cases h2 : (Finset.univ.filter fun i => v i && y i).card % 2 = 0
  · have h3 : (Finset.univ.filter fun i => v i && (x i ^^ y i)).card % 2 = 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  · have h3 : (Finset.univ.filter fun i => v i && (x i ^^ y i)).card % 2 ≠ 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  · have h3 : (Finset.univ.filter fun i => v i && (x i ^^ y i)).card % 2 ≠ 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num
  · have h3 : (Finset.univ.filter fun i => v i && (x i ^^ y i)).card % 2 = 0 := by omega
    simp only [h1, h2, h3, ↓reduceIte]; norm_num

private theorem sum_pauliSign {n : ℕ} (z : Fin n → Bool) :
    ∑ v : Fin n → Bool, pauliSign v z = if z = fun _ => false then ((2 : ℂ) ^ n) else 0 := by
  by_cases hz : z = fun _ => false
  · subst hz
    have h1 : ∀ v : Fin n → Bool, pauliSign v (fun _ => false) = 1 := fun v => by
      simp [pauliSign]
    simp_rw [h1]
    simp
  · simp only [hz, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, z i₀ = true := by
      by_contra hall; push Not at hall
      exact hz (funext fun i => by cases h : z i <;> [rfl; exact absurd h (hall i)])
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun v => Function.update v i₀ (!v i₀)
        invFun := fun v => Function.update v i₀ (!v i₀)
        left_inv := fun v => by funext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun v => by funext i; by_cases h : i = i₀ <;> simp [h] }
    have hneg : ∀ v : Fin n → Bool, pauliSign (flip v) z = -pauliSign v z := by
      intro v
      have hcard : (Finset.univ.filter fun i => flip v i && z i).card % 2 ≠
          (Finset.univ.filter fun i => v i && z i).card % 2 := by
        let S := Finset.univ.erase i₀
        have hS : Finset.univ = insert i₀ S := (Finset.insert_erase (Finset.mem_univ i₀)).symm
        have hiS : i₀ ∉ S := Finset.notMem_erase i₀ Finset.univ
        have heq_S : S.filter (fun i => flip v i && z i) = S.filter (fun i => v i && z i) :=
          Finset.filter_congr fun i hi => by
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [flip, Function.update, hne]
        rw [hS, Finset.filter_insert, Finset.filter_insert, heq_S]
        have hni : i₀ ∉ S.filter (fun i => v i && z i) := fun h => hiS (Finset.mem_filter.mp h).1
        cases hv : v i₀
        · simp only [flip, Equiv.coe_fn_mk, Function.update_self, hi₀, hv, Bool.not_false,
            Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            Finset.card_insert_of_notMem hni]
          omega
        · simp only [flip, Equiv.coe_fn_mk, Function.update_self, hi₀, hv, Bool.not_true,
            Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            Finset.card_insert_of_notMem hni]
          omega
      have hlt1 : (Finset.univ.filter fun i => flip v i && z i).card % 2 < 2 :=
        Nat.mod_lt _ (by omega)
      have hlt2 : (Finset.univ.filter fun i => v i && z i).card % 2 < 2 := Nat.mod_lt _ (by omega)
      simp only [pauliSign]
      by_cases h : (Finset.univ.filter fun i => v i && z i).card % 2 = 0
      · have h' : (Finset.univ.filter fun i => flip v i && z i).card % 2 ≠ 0 := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : (Finset.univ.filter fun i => flip v i && z i).card % 2 = 0 := by omega
        simp only [h, h', ↓reduceIte, neg_neg]
    have hsum : ∑ v : Fin n → Bool, pauliSign v z = ∑ v : Fin n → Bool, pauliSign (flip v) z :=
      (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
    have hneg_sum : ∑ v : Fin n → Bool, pauliSign (flip v) z =
        -∑ v : Fin n → Bool, pauliSign v z := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * ∑ v : Fin n → Bool, pauliSign v z = 0 := by
      calc
        (2 : ℂ) * ∑ v, pauliSign v z = (∑ v, pauliSign v z) + (∑ v, pauliSign v z) := by ring
        _ = (∑ v, pauliSign v z) + (∑ v, pauliSign (flip v) z) := by rw [← hsum]
        _ = 0 := by rw [hneg_sum, add_neg_cancel]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Real `n`-qubit Pauli matrix `X^u Z^v`. -/
private def pauliXZ {n : ℕ} (u v : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => if y = (fun i => x i ^^ u i) then pauliSign v x else 0

private theorem pauliXZ_transpose_mul {n : ℕ} (u v : Fin n → Bool) :
    (pauliXZ u v)ᵀ * pauliXZ u v = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, transpose_apply, pauliXZ, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun i => x₁ i ^^ u i)]
  · by_cases h : x₁ = x₂
    · subst h; simp [pauliSign_mul_self]
    · have hne : (fun i => x₁ i ^^ u i) ≠ (fun i => x₂ i ^^ u i) := fun heq => h <| by
        funext i
        have hi := congrFun heq i
        cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> cases hu : u i <;> simp_all
      simp [h, hne]
  · intro y _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem pauliXZ_mul_transpose {n : ℕ} (u v : Fin n → Bool) :
    pauliXZ u v * (pauliXZ u v)ᵀ = 1 := by
  ext y₁ y₂
  simp only [Matrix.mul_apply, transpose_apply, pauliXZ, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun i => y₁ i ^^ u i)]
  · have h1 : y₁ = fun i => (y₁ i ^^ u i) ^^ u i := by
      funext i; cases y₁ i <;> cases u i <;> rfl
    by_cases h : y₁ = y₂
    · subst h; simp only [← h1, ↓reduceIte, pauliSign_mul_self]
    · simp only [h, ← h1, Ne.symm h, ↓reduceIte, mul_zero]
  · intro x _ hne
    have hnot : y₁ ≠ fun i => x i ^^ u i := fun h => hne <| by
      funext i; rw [h]; dsimp; cases x i <;> cases u i <;> rfl
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem sum_pauliXZ_orthog {n : ℕ} (y₁ x₁ y₂ x₂ : Fin n → Bool) :
    ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
        pauliXZ u v y₁ x₁ * star (pauliXZ u v y₂ x₂) =
      if x₁ = x₂ ∧ y₁ = y₂ then ((2 : ℂ) ^ n) else 0 := by
  have hterm : ∀ u v : Fin n → Bool,
      pauliXZ u v y₁ x₁ * star (pauliXZ u v y₂ x₂) =
        if y₁ = (fun i => x₁ i ^^ u i) ∧ y₂ = (fun i => x₂ i ^^ u i) then
          pauliSign v (fun i => x₁ i ^^ x₂ i)
        else 0 := by
    intro u v
    simp only [pauliXZ, of_apply]
    by_cases h1 : y₁ = fun i => x₁ i ^^ u i <;> by_cases h2 : y₂ = fun i => x₂ i ^^ u i
    · simp only [h1, h2, ↓reduceIte, and_self, star_pauliSign, pauliSign_xor]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hterm]
  have hinner : ∀ u : Fin n → Bool,
      ∑ v : Fin n → Bool,
          (if y₁ = (fun i => x₁ i ^^ u i) ∧ y₂ = (fun i => x₂ i ^^ u i) then
            pauliSign v (fun i => x₁ i ^^ x₂ i)
          else 0) =
        if y₁ = (fun i => x₁ i ^^ u i) ∧ y₂ = (fun i => x₂ i ^^ u i) ∧ x₁ = x₂ then
          ((2 : ℂ) ^ n)
        else 0 := by
    intro u
    by_cases h12 : y₁ = (fun i => x₁ i ^^ u i) ∧ y₂ = (fun i => x₂ i ^^ u i)
    · simp only [h12, true_and, ↓reduceIte, sum_pauliSign]
      have hxiff : (fun i => x₁ i ^^ x₂ i) = (fun _ => false) ↔ x₁ = x₂ := by
        constructor
        · intro h; funext i
          have hi := congrFun h i
          cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
        · rintro rfl; funext i; exact Bool.xor_self _
      by_cases hx : x₁ = x₂
      · simp [hx]
      · simp [hx, hxiff.not.mpr hx]
    · simp only [h12, ↓reduceIte, Finset.sum_const_zero]
      have : ¬(y₁ = (fun i => x₁ i ^^ u i) ∧ y₂ = (fun i => x₂ i ^^ u i) ∧ x₁ = x₂) :=
        fun h => h12 ⟨h.1, h.2.1⟩
      simp [this]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (fun i => x₁ i ^^ y₁ i)]
  · have h1 : y₁ = fun i => x₁ i ^^ (x₁ i ^^ y₁ i) := by
      funext i; cases x₁ i <;> cases y₁ i <;> rfl
    by_cases hx : x₁ = x₂
    · subst hx
      by_cases hy : y₁ = y₂
      · subst hy; simp only [← h1, ↓reduceIte, and_self]
      · simp only [hy, ← h1, Ne.symm hy, and_false, false_and, ↓reduceIte]
    · simp [hx]
  · intro u _ hne
    have hnot : y₁ ≠ fun i => x₁ i ^^ u i := fun h => hne <| by
      funext i; rw [h]; dsimp; cases x₁ i <;> cases u i <;> rfl
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Exact LOCC state teleportation**: every bipartite density matrix `ρ` on `α × β` can be
prepared with fidelity `1` from `n` EPR pairs whenever `|β| ≤ 2^n`. -/
theorem exists_loccMap_epr_apply_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ)
    {n : ℕ} (hn : Fintype.card β ≤ 2 ^ n) :
    ∃ Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β, Γ.apply (eprState n) = ρ := by
  classical
  have hcard_le : Fintype.card β ≤ Fintype.card (Fin n → Bool) := by
    simpa [Fintype.card_fun] using hn
  obtain ⟨emb⟩ : Nonempty (β ↪ Fin n → Bool) := Function.Embedding.nonempty_of_card_le hcard_le
  let hH := hρ.posSemidef.isHermitian
  let U : Matrix (α × β) (α × β) ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hspec : ρ = U * diagonal (fun r => (lam r : ℂ)) * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hlam_sum : ∑ r : α × β, (lam r : ℂ) = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    simpa only [hρ.trace_eq_one, RCLike.ofReal_eq_complex_ofReal] using htr.symm
  have hU_col : ∀ r : α × β, ∑ p : α × β, star (U p r) * U p r = 1 := by
    intro r
    have hU : Uᴴ * U = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have h := congrFun (congrFun hU r) r
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] using h
  -- Alice's instrument indexed by `(r, u, v)`
  let Idx := (α × β) × (Fin n → Bool) × (Fin n → Bool)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let cNorm : ℝ := Real.sqrt ((2 : ℝ) ^ n)
  have hcNorm_pos : 0 < cNorm := Real.sqrt_pos.mpr (by positivity)
  have hcNorm_sq : (cNorm : ℂ) * (cNorm : ℂ) = ((2 : ℂ) ^ n) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  let A_op : Idx → Matrix α (Fin n → Bool) ℂ := fun ⟨r, u, v⟩ =>
    Matrix.of fun a x =>
      ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
        ∑ b : β, U (a, b) r * star (pauliXZ u v (emb b) x)
  have hA_tp : ∑ idx : Idx, (A_op idx)ᴴ * A_op idx = 1 := by
    ext x₁ x₂
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Idx, Fintype.sum_prod_type]
    have hinner : ∀ r : α × β,
        ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, ((A_op (r, u, v))ᴴ * A_op (r, u, v)) x₁ x₂ =
          if x₁ = x₂ then (lam r : ℂ) else 0 := by
      intro r
      have hterm : ∀ u v : Fin n → Bool,
          ((A_op (r, u, v))ᴴ * A_op (r, u, v)) x₁ x₂ =
            ((lam r : ℂ) / ((2 : ℂ) ^ n)) *
              ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
                star (U (a, b₁) r) * U (a, b₂) r *
                  (pauliXZ u v (emb b₁) x₁ * star (pauliXZ u v (emb b₂) x₂)) := by
        intro u v
        simp only [A_op, Matrix.mul_apply, conjTranspose_apply, of_apply, star_mul', star_div₀,
          star_sum, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
        have hcoef : ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
            ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) = (lam r : ℂ) / ((2 : ℂ) ^ n) := by
          rw [div_mul_div_comm, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg r), hcNorm_sq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← hcoef]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hswap : ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
            ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
              star (U (a, b₁) r) * U (a, b₂) r *
                (pauliXZ u v (emb b₁) x₁ * star (pauliXZ u v (emb b₂) x₂)) =
          ∑ a : α, ∑ b₁ : β, ∑ b₂ : β,
            star (U (a, b₁) r) * U (a, b₂) r *
              (∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
                pauliXZ u v (emb b₁) x₁ * star (pauliXZ u v (emb b₂) x₂)) := by
        let f : (Fin n → Bool) → (Fin n → Bool) → α → β → β → ℂ := fun u v a b₁ b₂ =>
          star (U (a, b₁) r) * U (a, b₂) r *
            (pauliXZ u v (emb b₁) x₁ * star (pauliXZ u v (emb b₂) x₂))
        change ∑ u, ∑ v, ∑ a, ∑ b₁, ∑ b₂, f u v a b₁ b₂ = _
        have h1 : ∀ u, ∑ v, ∑ a, ∑ b₁, ∑ b₂, f u v a b₁ b₂ =
            ∑ a, ∑ b₁, ∑ b₂, ∑ v, f u v a b₁ b₂ := fun u => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      rw [hswap]
      simp_rw [sum_pauliXZ_orthog]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [true_and, ↓reduceIte]
        have hdiag : ∀ a : α, ∀ b₁ : β,
            ∑ b₂ : β, star (U (a, b₁) r) * U (a, b₂) r *
              (if emb b₁ = emb b₂ then ((2 : ℂ) ^ n) else 0) =
            (star (U (a, b₁) r) * U (a, b₁) r) * ((2 : ℂ) ^ n) := by
          intro a b₁
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro b₂ _ hne
            have : emb b₁ ≠ emb b₂ := fun h => hne (emb.injective h).symm
            simp [this]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hdiag, ← Finset.sum_mul]
        have hcol : ∑ a : α, ∑ b₁ : β, star (U (a, b₁) r) * U (a, b₁) r = 1 := by
          simpa [Fintype.sum_prod_type] using hU_col r
        rw [hcol, one_mul]
        have h2ne : ((2 : ℂ) ^ n) ≠ 0 := by positivity
        field_simp [h2ne]
      · simp [hx]
    simp_rw [hinner]
    by_cases hx : x₁ = x₂
    · simpa [hx, Fintype.sum_prod_type] using hlam_sum
    · simp [hx]
  -- Bob's local CPTP channel given `(u, v)`: apply `pauliXZ u v` then project onto `β` via `Jᴴ`
  -- plus orthogonal complement Kraus operators mapping `y ∉ range emb` to `b₀`
  let b₀ : β := Classical.arbitrary β
  let J : Matrix (Fin n → Bool) β ℂ := Matrix.of fun y b => if y = emb b then 1 else 0
  let B_main (u v : Fin n → Bool) : Matrix β (Fin n → Bool) ℂ := Jᴴ * pauliXZ u v
  let B_comp (u v : Fin n → Bool) (y : Fin n → Bool) : Matrix β (Fin n → Bool) ℂ :=
    (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0) *
      pauliXZ u v
  let eB : Option (Fin n → Bool) ≃ Fin (Fintype.card (Option (Fin n → Bool))) :=
    Fintype.equivFin (Option (Fin n → Bool))
  let B_ops (u v : Fin n → Bool) :
      Fin (Fintype.card (Option (Fin n → Bool))) → Matrix β (Fin n → Bool) ℂ := fun j =>
    match eB.symm j with
    | none => B_main u v
    | some y => B_comp u v y
  have hB_tp : ∀ u v : Fin n → Bool,
      ∑ j : Fin (Fintype.card (Option (Fin n → Bool))), (B_ops u v j)ᴴ * B_ops u v j = 1 := by
    intro u v
    rw [Fintype.sum_equiv eB.symm _ (fun o =>
      match o with
      | none => (B_main u v)ᴴ * B_main u v
      | some y => (B_comp u v y)ᴴ * B_comp u v y)
      (fun j => by simp only [B_ops]; cases eB.symm j <;> rfl)]
    rw [Fintype.sum_option]
    have hP : J * Jᴴ + ∑ y : Fin n → Bool,
        (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0)ᴴ *
        (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0) =
        1 := by
      ext y₁ y₂
      rw [Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
      have hJJ : (J * Jᴴ) y₁ y₂ = if y₁ = y₂ ∧ ∃ b : β, emb b = y₁ then 1 else 0 := by
        simp only [J, Matrix.mul_apply, conjTranspose_apply, of_apply]
        by_cases h12 : y₁ = y₂
        · subst h12
          by_cases hex : ∃ b : β, emb b = y₁
          · obtain ⟨b, rfl⟩ := hex
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hne
              have : emb b ≠ emb b' := fun h => hne (emb.injective h).symm
              simp [this]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [true_and, hex, ↓reduceIte]
            exact Finset.sum_eq_zero fun b _ => by
              have : y₁ ≠ emb b := fun h => hex ⟨b, h.symm⟩
              simp [this]
        · simp only [h12, false_and, ↓reduceIte]
          exact Finset.sum_eq_zero fun b _ => by
            by_cases h1 : y₁ = emb b
            · have h2 : y₂ ≠ emb b := fun h => h12 (h1.trans h.symm)
              simp [h1, h2]
            · simp [h1]
      have hcomp_sum : (∑ y : Fin n → Bool,
          ((Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0)ᴴ *
          (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0))
            y₁ y₂) =
          if y₁ = y₂ ∧ ¬∃ b : β, emb b = y₁ then 1 else 0 := by
        rw [Finset.sum_eq_single y₁]
        · simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
          rw [Finset.sum_eq_single b₀]
          · by_cases h12 : y₁ = y₂
            · subst h12; by_cases hex : ∃ b' : β, emb b' = y₁ <;> simp [hex]
            · simp [h12, Ne.symm h12]
          · intro b _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro y _ hne
          simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
          exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hJJ, hcomp_sum]
      by_cases h12 : y₁ = y₂
      · subst h12; by_cases hex : ∃ b : β, emb b = y₁ <;> simp [hex]
      · simp [h12]
    have hP_real : (pauliXZ u v)ᴴ = (pauliXZ u v)ᵀ := by
      ext y x
      simp only [conjTranspose_apply, transpose_apply, pauliXZ, of_apply]
      split_ifs <;> simp [star_pauliSign]
    have hPt_mul : (pauliXZ u v)ᴴ * pauliXZ u v = 1 := by
      rw [hP_real]
      exact pauliXZ_transpose_mul u v
    have hfac : (B_main u v)ᴴ * B_main u v + ∑ y : Fin n → Bool, (B_comp u v y)ᴴ * B_comp u v y =
        (pauliXZ u v)ᴴ *
          (J * Jᴴ + ∑ y : Fin n → Bool,
            (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0)ᴴ *
            (Matrix.of fun b z => if b = b₀ ∧ z = y ∧ ¬∃ b' : β, emb b' = y then (1 : ℂ) else 0)) *
          pauliXZ u v := by
      simp only [B_main, B_comp, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    rw [hfac, hP, Matrix.mul_one, hPt_mul]
  -- Assemble the 1-round LOCC protocol
  let Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β :=
    .aliceMsg (Fintype.card Idx) α (fun i => A_op (eIdx.symm i))
      (by
        rw [Fintype.sum_equiv eIdx.symm
          (fun i => (A_op (eIdx.symm i))ᴴ * A_op (eIdx.symm i))
          (fun p => (A_op p)ᴴ * A_op p) (fun _ => rfl)]
        exact hA_tp)
      (fun i =>
        let p := eIdx.symm i
        .localOp 1 (Fintype.card (Option (Fin n → Bool)))
          (fun _ => 1) (B_ops p.2.1 p.2.2) (by simp) (hB_tp p.2.1 p.2.2))
  refine ⟨Γ, ?_⟩
  simp only [Γ, LOCCMap.apply_aliceMsg, LOCCMap.apply_localOp, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]
  rw [Fintype.sum_equiv eIdx.symm _ (fun p : Idx =>
    ∑ j : Fin (Fintype.card (Option (Fin n → Bool))),
      ((1 : Matrix α α ℂ) ⊗ₖ B_ops p.2.1 p.2.2 j) *
        ((A_op p ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * eprState n *
          (A_op p ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) *
        ((1 : Matrix α α ℂ) ⊗ₖ B_ops p.2.1 p.2.2 j)ᴴ) (fun _ => rfl)]
  have hcombine : ∀ (p : Idx) (j : Fin (Fintype.card (Option (Fin n → Bool)))),
      ((1 : Matrix α α ℂ) ⊗ₖ B_ops p.2.1 p.2.2 j) *
        ((A_op p ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * eprState n *
          (A_op p ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))ᴴ) *
        ((1 : Matrix α α ℂ) ⊗ₖ B_ops p.2.1 p.2.2 j)ᴴ =
      (A_op p ⊗ₖ B_ops p.2.1 p.2.2 j) * eprState n * (A_op p ⊗ₖ B_ops p.2.1 p.2.2 j)ᴴ := by
    intro p j
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc, kronecker_conjTranspose, kronecker_conjTranspose, kronecker_conjTranspose,
      conjTranspose_one, kronecker_mul, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  simp_rw [hcombine]
  -- Evaluate `(A_op (r, u, v) ⊗ₖ B_ops u v j) *ᵥ maxEntangled` for `j = none` vs `j = some y`
  have hvec_none : ∀ (r : α × β) (u v : Fin n → Bool),
      (A_op (r, u, v) ⊗ₖ B_main u v) *ᵥ (maxEntangled (Fin n → Bool)).ofLp =
        (((Real.sqrt (lam r) : ℂ) / ((2 : ℂ) ^ n)) • fun p : α × β => U p r) := by
    intro r u v
    ext ⟨a, b⟩
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, maxEntangled_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    have hdiag : ∀ x₁ : Fin n → Bool,
        ∑ x₂ : Fin n → Bool, A_op (r, u, v) a x₁ * B_main u v b x₂ *
          (if x₁ = x₂ then (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) else 0) =
        A_op (r, u, v) a x₁ * B_main u v b x₁ * ((cNorm : ℂ)⁻¹) := by
      intro x₁
      rw [Finset.sum_eq_single x₁]
      · simp [cNorm]
      · intro x₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun x₁ _ => hdiag x₁, ← Finset.sum_mul]
    have hB_ent : ∀ x : Fin n → Bool, B_main u v b x = pauliXZ u v (emb b) x := by
      intro x
      simp only [B_main, Matrix.mul_apply, conjTranspose_apply, J, of_apply]
      rw [Finset.sum_eq_single (emb b)]
      · simp
      · intro y _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hB_ent, A_op, of_apply]
    have hsum_x : ∑ x : Fin n → Bool,
        (((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
          ∑ b' : β, U (a, b') r * star (pauliXZ u v (emb b') x)) *
          pauliXZ u v (emb b) x =
        ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) * U (a, b) r := by
      have h1 : ∀ x : Fin n → Bool,
          (((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
            ∑ b' : β, U (a, b') r * star (pauliXZ u v (emb b') x)) *
            pauliXZ u v (emb b) x =
          ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
            ∑ b' : β, U (a, b') r * (pauliXZ u v (emb b') x * pauliXZ u v (emb b) x) := by
        intro x
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun b' _ => ?_
        have hst : star (pauliXZ u v (emb b') x) = pauliXZ u v (emb b') x := by
          simp only [pauliXZ, of_apply]; split_ifs <;> simp [star_pauliSign]
        rw [hst]; ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      have horth : ∀ b' : β,
          ∑ x : Fin n → Bool, U (a, b') r * (pauliXZ u v (emb b') x * pauliXZ u v (emb b) x) =
            if b' = b then U (a, b) r else 0 := by
        intro b'
        rw [← Finset.mul_sum]
        have hmul : ∑ x : Fin n → Bool, pauliXZ u v (emb b') x * pauliXZ u v (emb b) x =
            (pauliXZ u v * (pauliXZ u v)ᵀ) (emb b') (emb b) := by
          simp [Matrix.mul_apply, transpose_apply]
        rw [hmul, pauliXZ_mul_transpose, Matrix.one_apply]
        by_cases hbb : b' = b
        · subst hbb; simp
        · have hne : emb b' ≠ emb b := fun h => hbb (emb.injective h)
          simp [hbb, hne]
      simp_rw [horth]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_x]
    have hc2 : (cNorm : ℂ)⁻¹ * (cNorm : ℂ)⁻¹ = ((2 : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, hcNorm_sq]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      (Real.sqrt (lam r) : ℂ) * (cNorm : ℂ)⁻¹ * U (a, b) r * (cNorm : ℂ)⁻¹
        = (Real.sqrt (lam r) : ℂ) * ((cNorm : ℂ)⁻¹ * (cNorm : ℂ)⁻¹) * U (a, b) r := by ring
      _ = (Real.sqrt (lam r) : ℂ) * ((2 : ℂ) ^ n)⁻¹ * U (a, b) r := by rw [hc2]
  have hvec_some : ∀ (r : α × β) (u v y : Fin n → Bool),
      (A_op (r, u, v) ⊗ₖ B_comp u v y) *ᵥ (maxEntangled (Fin n → Bool)).ofLp = 0 := by
    intro r u v y
    ext ⟨a, b⟩
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, maxEntangled_apply,
      Pi.zero_apply]
    have hdiag : ∀ x₁ : Fin n → Bool,
        ∑ x₂ : Fin n → Bool, A_op (r, u, v) a x₁ * B_comp u v y b x₂ *
          (if x₁ = x₂ then (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) else 0) =
        A_op (r, u, v) a x₁ * B_comp u v y b x₁ *
          (((Real.sqrt (Fintype.card (Fin n → Bool)))⁻¹ : ℝ) : ℂ) := by
      intro x₁
      rw [Finset.sum_eq_single x₁]
      · simp
      · intro x₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [Finset.sum_congr rfl fun x₁ _ => hdiag x₁, ← Finset.sum_mul]
    have hB_ent : ∀ x : Fin n → Bool, B_comp u v y b x =
        if b = b₀ ∧ ¬∃ b' : β, emb b' = y then pauliXZ u v y x else 0 := by
      intro x
      simp only [B_comp, Matrix.mul_apply, of_apply]
      rw [Finset.sum_eq_single y]
      · by_cases h : b = b₀ ∧ ¬∃ b' : β, emb b' = y <;> simp [h]
      · intro z _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hB_ent]
    by_cases hcond : b = b₀ ∧ ¬∃ b' : β, emb b' = y
    · have hif : ∀ x : Fin n → Bool,
          (if b = b₀ ∧ ¬∃ b' : β, emb b' = y then pauliXZ u v y x else 0) = pauliXZ u v y x :=
        fun x => ite_eq_left hcond
      simp_rw [hif]
      have h0 : ∑ x : Fin n → Bool, A_op (r, u, v) a x * pauliXZ u v y x = 0 := by
        have h1 : ∀ x : Fin n → Bool,
            A_op (r, u, v) a x * pauliXZ u v y x =
            ((Real.sqrt (lam r) : ℂ) / (cNorm : ℂ)) *
              ∑ b' : β, U (a, b') r * (pauliXZ u v (emb b') x * pauliXZ u v y x) := by
          intro x
          simp only [A_op, of_apply]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun b' _ => ?_
          have hst : star (pauliXZ u v (emb b') x) = pauliXZ u v (emb b') x := by
            simp only [pauliXZ, of_apply]; split_ifs <;> simp [star_pauliSign]
          rw [hst]; ring
        simp_rw [h1, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner0 : ∀ b' : β,
            ∑ x : Fin n → Bool, U (a, b') r * (pauliXZ u v (emb b') x * pauliXZ u v y x) = 0 := by
          intro b'
          rw [← Finset.mul_sum]
          have hmul : ∑ x : Fin n → Bool, pauliXZ u v (emb b') x * pauliXZ u v y x =
              (pauliXZ u v * (pauliXZ u v)ᵀ) (emb b') y := by
            simp [Matrix.mul_apply, transpose_apply]
          have hne : emb b' ≠ y := fun h => hcond.2 ⟨b', h⟩
          rw [hmul, pauliXZ_mul_transpose, Matrix.one_apply_ne hne, mul_zero]
        simp [hinner0]
      rw [h0, zero_mul]
    · have hif : ∀ x : Fin n → Bool,
          (if b = b₀ ∧ ¬∃ b' : β, emb b' = y then pauliXZ u v y x else 0) = 0 :=
        fun x => ite_eq_right fun hp => absurd hp hcond
      simp_rw [hif]
      simp
  have hpure_conj : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix κ ι ℂ)
      (ψ : EuclideanSpace ℂ ι),
      M * pureState ψ * Mᴴ = Matrix.of fun p q => (M *ᵥ ψ.ofLp) p * star ((M *ᵥ ψ.ofLp) q) := by
    intro ι κ _ _ M ψ
    ext p q
    simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, of_apply, mulVec, dotProduct,
      star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsum_B : ∀ p : Idx,
      ∑ j : Fin (Fintype.card (Option (Fin n → Bool))),
        (A_op p ⊗ₖ B_ops p.2.1 p.2.2 j) * eprState n * (A_op p ⊗ₖ B_ops p.2.1 p.2.2 j)ᴴ =
      Matrix.of fun a b =>
        ((lam p.1 : ℂ) / (((2 : ℂ) ^ n) * ((2 : ℂ) ^ n))) * (U a p.1 * star (U b p.1)) := by
    rintro ⟨r, u, v⟩
    rw [Fintype.sum_equiv eB.symm _ (fun o =>
      match o with
      | none => (A_op (r, u, v) ⊗ₖ B_main u v) * eprState n * (A_op (r, u, v) ⊗ₖ B_main u v)ᴴ
      | some y => (A_op (r, u, v) ⊗ₖ B_comp u v y) * eprState n *
          (A_op (r, u, v) ⊗ₖ B_comp u v y)ᴴ)
      (fun j => by simp only [B_ops]; cases eB.symm j <;> rfl)]
    rw [Fintype.sum_option, eprState_eq]
    have hsome0 : ∑ y : Fin n → Bool,
        (A_op (r, u, v) ⊗ₖ B_comp u v y) * pureState (maxEntangled (Fin n → Bool)) *
          (A_op (r, u, v) ⊗ₖ B_comp u v y)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hpure_conj, hvec_some]
      ext p q; simp
    rw [hsome0, add_zero, hpure_conj, hvec_none]
    ext p q
    simp only [of_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_div₀, Complex.star_def,
      Complex.conj_ofReal, map_pow, map_ofNat]
    have hsq : (Real.sqrt (lam r) : ℂ) * (Real.sqrt (lam r) : ℂ) = (lam r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg r)]
    rw [← hsq]
    ring
  simp_rw [hsum_B]
  ext p q
  rw [Matrix.sum_apply, hspec, Matrix.mul_apply]
  change (∑ x : (α × β) × ((Fin n → Bool) × (Fin n → Bool)),
      ((lam x.1 : ℂ) / ((2 : ℂ) ^ n * (2 : ℂ) ^ n) * (U p x.1 * star (U q x.1)))) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hrhs : (U * diagonal (fun r => (lam r : ℂ))) p r * Uᴴ r q =
      U p r * (lam r : ℂ) * star (U q r) := by
    rw [mul_diagonal, conjTranspose_apply]
  rw [hrhs]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := by positivity
  field_simp [h2ne]

end EPRAndTeleportation

section OneShotMeasures

/-! ### Definitions 2.4–2.5: One-shot entanglement cost and distillable entanglement -/

/-- **One-shot entanglement cost** (Definition 2.4, `main.tex:269–275`):
`E_C^ε(ρ_{AB}) = inf { n : ℕ | ∃ LOCC map Γ, 1 - F(ρ_{AB}, Γ(Φ^{⊗ n})) ≤ ε }`. -/
noncomputable def oneShotEntanglementCost {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β),
    r = (n : ℝ) ∧ 1 - fidelity ρ (Γ.apply (eprState n)) ≤ ε}

theorem oneShotEntanglementCost_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) :
    oneShotEntanglementCost ε ρ =
      sInf {r : ℝ | ∃ (n : ℕ) (Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β),
        r = (n : ℝ) ∧ 1 - fidelity ρ (Γ.apply (eprState n)) ≤ ε} := by
  rfl

theorem oneShotEntanglementCost_bddBelow {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) :
    BddBelow {r : ℝ | ∃ (n : ℕ) (Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β),
      r = (n : ℝ) ∧ 1 - fidelity ρ (Γ.apply (eprState n)) ≤ ε} :=
  ⟨0, by rintro r ⟨n, _, rfl, _⟩; exact Nat.cast_nonneg n⟩

theorem oneShotEntanglementCost_nonempty {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    {r : ℝ | ∃ (n : ℕ) (Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β),
      r = (n : ℝ) ∧ 1 - fidelity ρ (Γ.apply (eprState n)) ≤ ε}.Nonempty := by
  let n := Nat.clog 2 (Fintype.card β)
  have hn : Fintype.card β ≤ 2 ^ n := Nat.le_pow_clog (by norm_num) (Fintype.card β)
  obtain ⟨Γ, hΓ⟩ := exists_loccMap_epr_apply_eq hρ hn
  refine ⟨(n : ℝ), n, Γ, rfl, ?_⟩
  rw [hΓ, fidelity_self hρ, sub_self]
  exact hε

theorem oneShotEntanglementCost_nonneg {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) :
    0 ≤ oneShotEntanglementCost ε ρ := by
  rw [oneShotEntanglementCost_eq]
  exact Real.sInf_nonneg fun r ⟨n, _, hr, _⟩ => hr ▸ Nat.cast_nonneg n

theorem oneShotEntanglementCost_le {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ε : ℝ} {ρ : Matrix (α × β) (α × β) ℂ}
    {n : ℕ} (Γ : LOCCMap (Fin n → Bool) (Fin n → Bool) α β)
    (h : 1 - fidelity ρ (Γ.apply (eprState n)) ≤ ε) :
    oneShotEntanglementCost ε ρ ≤ (n : ℝ) :=
  csInf_le (oneShotEntanglementCost_bddBelow ε ρ) ⟨n, Γ, rfl, h⟩

theorem oneShotEntanglementCost_le_clog {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε : 0 ≤ ε) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    oneShotEntanglementCost ε ρ ≤ (Nat.clog 2 (Fintype.card β) : ℝ) := by
  let n := Nat.clog 2 (Fintype.card β)
  obtain ⟨Γ, hΓ⟩ := exists_loccMap_epr_apply_eq hρ (Nat.le_pow_clog (by norm_num) (Fintype.card β))
  exact oneShotEntanglementCost_le Γ (by rw [hΓ, fidelity_self hρ, sub_self]; exact hε)

theorem oneShotEntanglementCost_eq_zero_of_isSeparable {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ε : ℝ} (hε : 0 ≤ ε)
    {σ : Matrix (α × β) (α × β) ℂ} (hσ : IsSeparable σ) :
    oneShotEntanglementCost ε σ = 0 := by
  have hle : oneShotEntanglementCost ε σ ≤ 0 := by
    obtain ⟨Γ, hΓ⟩ := exists_loccMap_const_of_isSeparable
      (α := Fin 0 → Bool) (β := Fin 0 → Bool) hσ
    have h0 := oneShotEntanglementCost_le (ε := ε) (ρ := σ) (n := 0) Γ
      (by
        rw [hΓ (eprState 0) (isDensityMatrix_eprState 0),
          fidelity_self (isDensityMatrix_of_isSeparable hσ), sub_self]
        exact hε)
    simpa using h0
  exact le_antisymm hle (oneShotEntanglementCost_nonneg ε σ)

theorem oneShotEntanglementCost_eq_zero_of_one_le {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε : 1 ≤ ε) (ρ : Matrix (α × β) (α × β) ℂ) :
    oneShotEntanglementCost ε ρ = 0 := by
  have hle : oneShotEntanglementCost ε ρ ≤ 0 := by
    obtain ⟨Γ, _⟩ := exists_loccMap_const_of_isSeparable
      (α := Fin 0 → Bool) (β := Fin 0 → Bool) (isSeparable_maximallyMixed (ι := α) (κ := β))
    have h0 := oneShotEntanglementCost_le (ε := ε) (ρ := ρ) (n := 0) Γ
      (by linarith [fidelity_nonneg ρ (Γ.apply (eprState 0))])
    simpa using h0
  exact le_antisymm hle (oneShotEntanglementCost_nonneg ε ρ)

/-- **One-shot distillable entanglement** (Definition 2.5, `main.tex:277–284`):
`E_D^ε(ρ_{AB}) = sup { m : ℕ | ∃ LOCC map Γ, 1 - F(Γ(ρ_{AB}), Φ^{⊗ m}) ≤ ε }`. -/
noncomputable def oneShotDistillableEntanglement {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (m : ℕ) (Γ : LOCCMap α β (Fin m → Bool) (Fin m → Bool)),
    r = (m : ℝ) ∧ 1 - fidelity (Γ.apply ρ) (eprState m) ≤ ε}

theorem oneShotDistillableEntanglement_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ε : ℝ) (ρ : Matrix (α × β) (α × β) ℂ) :
    oneShotDistillableEntanglement ε ρ =
      sSup {r : ℝ | ∃ (m : ℕ) (Γ : LOCCMap α β (Fin m → Bool) (Fin m → Bool)),
        r = (m : ℝ) ∧ 1 - fidelity (Γ.apply ρ) (eprState m) ≤ ε} := by
  rfl

theorem oneShotDistillableEntanglement_nonempty {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ε : ℝ} (hε : 0 ≤ ε)
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    {r : ℝ | ∃ (m : ℕ) (Γ : LOCCMap α β (Fin m → Bool) (Fin m → Bool)),
      r = (m : ℝ) ∧ 1 - fidelity (Γ.apply ρ) (eprState m) ≤ ε}.Nonempty := by
  have hsep0 : IsSeparable (eprState 0) := by
    have h1 : eprState 0 = (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) ⊗ₖ
        (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have ha : a₁ = a₂ := Subsingleton.elim _ _
      have hb : b₁ = b₂ := Subsingleton.elim _ _
      have hab : a₁ = b₁ := Subsingleton.elim _ _
      subst ha hb hab
      simp [eprState, pureState_apply, maxEntangled_apply, kroneckerMap_apply]
    rw [h1]
    refine isSeparable_kronecker ⟨PosSemidef.one, ?_⟩ ⟨PosSemidef.one, ?_⟩ <;>
      simp [trace_one]
  obtain ⟨Γ, hΓ⟩ := exists_loccMap_const_of_isSeparable (α := α) (β := β) hsep0
  refine ⟨0, 0, Γ, by simp, ?_⟩
  rw [hΓ ρ hρ, fidelity_self (isDensityMatrix_eprState 0), sub_self]
  exact hε

theorem oneShotDistillableEntanglement_bddAbove {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε : ε < 1) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    BddAbove {r : ℝ | ∃ (m : ℕ) (Γ : LOCCMap α β (Fin m → Bool) (Fin m → Bool)),
      r = (m : ℝ) ∧ 1 - fidelity (Γ.apply ρ) (eprState m) ≤ ε} := by
  refine ⟨(relativeEntropyOfEntanglement ρ + 1) / (1 - ε), ?_⟩
  rintro r ⟨m, Γ, rfl, hfid⟩
  have hΓρ : IsDensityMatrix (Γ.apply ρ) := Γ.isDensityMatrix_apply hρ
  have hlow := relativeEntropyOfEntanglement_ge_of_fidelity_maxEntangled hΓρ
  rw [← eprState_eq m] at hlow
  have hlog : Real.logb 2 (Fintype.card (Fin m → Bool) : ℝ) = (m : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog] at hlow
  have hER_le : relativeEntropyOfEntanglement (Γ.apply ρ) ≤ relativeEntropyOfEntanglement ρ :=
    Γ.relativeEntropyOfEntanglement_apply_le hρ
  have hbin : binEntropyBits (fidelity (Γ.apply ρ) (eprState m)) ≤ 1 :=
    binEntropyBits_le_one _
  have hF_ge : 1 - ε ≤ fidelity (Γ.apply ρ) (eprState m) := by linarith
  have hmul : (1 - ε) * (m : ℝ) ≤ fidelity (Γ.apply ρ) (eprState m) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hF_ge (Nat.cast_nonneg m)
  rw [le_div_iff₀ (sub_pos.mpr hε)]
  linarith

theorem oneShotDistillableEntanglement_le_div {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    oneShotDistillableEntanglement ε ρ ≤ (relativeEntropyOfEntanglement ρ + 1) / (1 - ε) := by
  rw [oneShotDistillableEntanglement_eq]
  refine csSup_le (oneShotDistillableEntanglement_nonempty hε0 hρ) ?_
  rintro r ⟨m, Γ, rfl, hfid⟩
  have hbdd := oneShotDistillableEntanglement_bddAbove hε1 hρ
  -- Directly invoke the same upper bound
  have hΓρ : IsDensityMatrix (Γ.apply ρ) := Γ.isDensityMatrix_apply hρ
  have hlow := relativeEntropyOfEntanglement_ge_of_fidelity_maxEntangled hΓρ
  rw [← eprState_eq m] at hlow
  have hlog : Real.logb 2 (Fintype.card (Fin m → Bool) : ℝ) = (m : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog] at hlow
  have hER_le : relativeEntropyOfEntanglement (Γ.apply ρ) ≤ relativeEntropyOfEntanglement ρ :=
    Γ.relativeEntropyOfEntanglement_apply_le hρ
  have hbin : binEntropyBits (fidelity (Γ.apply ρ) (eprState m)) ≤ 1 :=
    binEntropyBits_le_one _
  have hmul : (1 - ε) * (m : ℝ) ≤ fidelity (Γ.apply ρ) (eprState m) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
  rw [le_div_iff₀ (sub_pos.mpr hε1)]
  linarith

theorem le_oneShotDistillableEntanglement {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε1 : ε < 1) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ)
    {m : ℕ} (Γ : LOCCMap α β (Fin m → Bool) (Fin m → Bool))
    (h : 1 - fidelity (Γ.apply ρ) (eprState m) ≤ ε) :
    (m : ℝ) ≤ oneShotDistillableEntanglement ε ρ :=
  le_csSup (oneShotDistillableEntanglement_bddAbove hε1 hρ) ⟨m, Γ, rfl, h⟩

theorem oneShotDistillableEntanglement_nonneg {α β : Type} [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ oneShotDistillableEntanglement ε ρ := by
  obtain ⟨r, m, Γ, rfl, hfid⟩ := oneShotDistillableEntanglement_nonempty hε0 hρ
  exact (Nat.cast_nonneg m).trans (le_oneShotDistillableEntanglement hε1 hρ Γ hfid)

end OneShotMeasures

section AsymptoticMeasuresAndExtremality

/-! ### Definitions 2.6–2.7 (repaired) and extremality `E_D^∞ ≤ E_R^∞ ≤ E_C^∞` -/

/-- **Asymptotic IID distillable entanglement** (Definition 2.6, `main.tex:289–295`):
`E_D^∞(ρ) = inf_{ε ∈ (0, 1)} liminf_{t → ∞} (1 / t) E_D^ε(ρ^{⊗ t})`.
(Excluding `ε = 1` avoids the degenerate `+∞` regime where `1 - F ≤ 1` holds for every `m`.) -/
noncomputable def asymptoticDistillableEntanglement {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
    x = Filter.liminf (fun t : ℕ =>
      oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop}

theorem asymptoticDistillableEntanglement_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) :
    asymptoticDistillableEntanglement ρ =
      sInf {x : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
        x = Filter.liminf (fun t : ℕ =>
          oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop} := by
  rfl

/-- **Asymptotic IID entanglement cost** (repaired Definition 2.7, `main.tex:297–303`):
`E_C^∞(ρ) = sup_{ε ∈ (0, 1]} limsup_{t → ∞} (1 / t) E_C^ε(ρ^{⊗ t})`.
(Replacing the literal `inf_{ε ∈ (0, 1]}` typo in `main.tex:301` by `sup_{ε ∈ (0, 1]}`;
see `asymptoticEntanglementCost_inf_counterexample` below.) -/
noncomputable def asymptoticEntanglementCost {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
    x = Filter.limsup (fun t : ℕ =>
      oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop}

theorem asymptoticEntanglementCost_eq {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ρ : Matrix (α × β) (α × β) ℂ) :
    asymptoticEntanglementCost ρ =
      sSup {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        x = Filter.limsup (fun t : ℕ =>
          oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop} := by
  rfl

/-- **Case-1 Counterexample to literal Definition 2.7 (`main.tex:301`)**:
taking `inf` instead of `sup` over `ε ∈ (0, 1]` evaluates to `0` on the Bell state `Φ = eprState 1`
(attained at `ε = 1`), contradicting `E_R^∞(Φ) = 1 ≤ E_C^∞(Φ)`. -/
theorem asymptoticEntanglementCost_inf_counterexample :
    sInf {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) Filter.atTop} = 0 ∧
      regularisedRelativeEntropyOfEntanglement (eprState 1) = 1 := by
  have h1 : ∀ t : ℕ, oneShotEntanglementCost 1 (bipartitePower (eprState 1) t) / (t : ℝ) = 0 := by
    intro t
    rw [oneShotEntanglementCost_eq_zero_of_one_le le_rfl, zero_div]
  have h0_mem : (0 : ℝ) ∈ {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) Filter.atTop} := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp_rw [h1]
    exact (Filter.limsup_const (0 : ℝ)).symm
  have hnn : ∀ x ∈ {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) Filter.atTop},
      0 ≤ x := by
    rintro x ⟨ε, ⟨hε0, _⟩, rfl⟩
    have hbdd_abv : IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun t : ℕ => oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) := by
      refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
      have hclog : oneShotEntanglementCost ε (bipartitePower (eprState 1) t) ≤ (t : ℝ) := by
        have h := oneShotEntanglementCost_le_clog hε0.le
          (isDensityMatrix_bipartitePower (isDensityMatrix_eprState 1) t)
        have hcard : Fintype.card (Fin t → Fin 1 → Bool) = 2 ^ t := by
          simp
        rw [hcard, Nat.clog_pow _ _ (by norm_num)] at h
        exact h
      exact (div_le_one (by exact_mod_cast (by omega : 0 < t))).mpr hclog
    have hcobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun _ : ℕ => (0 : ℝ)) :=
      (tendsto_const_nhds (x := (0 : ℝ))).isCoboundedUnder_le
    have hle := Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun t : ℕ =>
        div_nonneg (oneShotEntanglementCost_nonneg ε _) (Nat.cast_nonneg t))
      hcobdd hbdd_abv
    simpa [Filter.limsup_const] using hle
  have hinf0 : sInf {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower (eprState 1) t) / (t : ℝ)) Filter.atTop} = 0 :=
    le_antisymm (csInf_le ⟨0, hnn⟩ h0_mem) (Real.sInf_nonneg hnn)
  have hER : regularisedRelativeEntropyOfEntanglement (eprState 1) = 1 := by
    have htend := tendsto_relativeEntropyOfEntanglement_bipartitePower_div
      (isDensityMatrix_eprState 1)
    have hval : ∀ t : ℕ, 1 ≤ t →
        relativeEntropyOfEntanglement (bipartitePower (eprState 1) t) / (t : ℝ) = 1 := by
      intro t ht
      let e : (Fin t → Fin 1 → Bool) ≃ (Fin t → Bool) :=
        Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
      have hreidx : Matrix.reindex (Equiv.prodCongr e e) (Equiv.prodCongr e e)
          (bipartitePower (eprState 1) t) = eprState t := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Prod.map_apply, bipartitePower_apply, eprState,
          pureState_apply, maxEntangled_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_one, e]
        by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
        · subst h1 h2
          simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_mul,
            ← mul_inv, Real.mul_self_sqrt (by norm_num), ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            ← mul_inv, Real.mul_self_sqrt (by positivity), inv_pow]
        · simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, a₂ i₀ ≠ b₂ i₀ := by
            by_contra h; push Not at h; exact h2 (funext h)
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hne : (Equiv.funUnique (Fin 1) Bool).symm (a₂ i₀) ≠
              (Equiv.funUnique (Fin 1) Bool).symm (b₂ i₀) :=
            fun h => hi₀ ((Equiv.funUnique (Fin 1) Bool).symm.injective h)
          simp only [Equiv.piCongrRight_symm_apply, Pi.map_apply, hne, ↓reduceIte, star_zero,
            mul_zero]
        · simp only [h1, h2, ↓reduceIte, zero_mul]
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, a₁ i₀ ≠ b₁ i₀ := by
            by_contra h; push Not at h; exact h1 (funext h)
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hne : (Equiv.funUnique (Fin 1) Bool).symm (a₁ i₀) ≠
              (Equiv.funUnique (Fin 1) Bool).symm (b₁ i₀) :=
            fun h => hi₀ ((Equiv.funUnique (Fin 1) Bool).symm.injective h)
          simp only [Equiv.piCongrRight_symm_apply, Pi.map_apply, hne, ↓reduceIte, zero_mul]
        · simp only [h1, h2, ↓reduceIte, zero_mul]
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin t, a₁ i₀ ≠ b₁ i₀ := by
            by_contra h; push Not at h; exact h1 (funext h)
          refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          have hne : (Equiv.funUnique (Fin 1) Bool).symm (a₁ i₀) ≠
              (Equiv.funUnique (Fin 1) Bool).symm (b₁ i₀) :=
            fun h => hi₀ ((Equiv.funUnique (Fin 1) Bool).symm.injective h)
          simp only [Equiv.piCongrRight_symm_apply, Pi.map_apply, hne, ↓reduceIte, zero_mul]
      have hERt : relativeEntropyOfEntanglement (bipartitePower (eprState 1) t) = (t : ℝ) := by
        rw [← relativeEntropyOfEntanglement_reindex_prodCongr e e
          (isDensityMatrix_bipartitePower (isDensityMatrix_eprState 1) t), hreidx,
          relativeEntropyOfEntanglement_eprState]
      rw [hERt, div_self (by exact_mod_cast (by omega : t ≠ 0))]
    have htend1 : Tendsto
        (fun t : ℕ => relativeEntropyOfEntanglement (bipartitePower (eprState 1) t) / (t : ℝ))
        Filter.atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => (hval t ht).symm⟩)
    exact tendsto_nhds_unique htend htend1
  exact ⟨hinf0, hER⟩

/-- **Lower extremality** (`main.tex:307, 743`): `E_D^∞(ρ) ≤ E_R^∞(ρ)` for every bipartite state
`ρ`. -/
theorem asymptoticDistillableEntanglement_le_regularisedRelativeEntropy {α β : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    asymptoticDistillableEntanglement ρ ≤ regularisedRelativeEntropyOfEntanglement ρ := by
  have hER_nn : 0 ≤ regularisedRelativeEntropyOfEntanglement ρ :=
    regularisedRelativeEntropyOfEntanglement_nonneg hρ
  have hS_bdd : BddBelow {x : ℝ | ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      x = Filter.liminf (fun t : ℕ =>
        oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop} := by
    refine ⟨0, ?_⟩
    rintro x ⟨ε, ⟨hε0, hε1⟩, rfl⟩
    have hbdd_abv : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) := by
      refine ⟨(relativeEntropyOfEntanglement ρ + 1) / (1 - ε), Filter.eventually_map.mpr ?_⟩
      refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
      have hdt := oneShotDistillableEntanglement_le_div hε0.le hε1
        (isDensityMatrix_bipartitePower hρ t)
      have hsub := subadditive_relativeEntropyOfEntanglement_bipartitePower hρ
      have hER_le : relativeEntropyOfEntanglement (bipartitePower ρ t) ≤
          (t : ℝ) * relativeEntropyOfEntanglement ρ := by
        have h1 : ∀ k : ℕ, relativeEntropyOfEntanglement (bipartitePower ρ k) ≤
            (k : ℝ) * relativeEntropyOfEntanglement ρ := by
          intro k
          induction k with
          | zero =>
            have hsep0 : IsSeparable (bipartitePower ρ 0) := by
              have h1 : bipartitePower ρ 0 = (1 : Matrix (Fin 0 → α) (Fin 0 → α) ℂ) ⊗ₖ
                  (1 : Matrix (Fin 0 → β) (Fin 0 → β) ℂ) := by
                ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
                have ha : a₁ = a₂ := Subsingleton.elim _ _
                have hb : b₁ = b₂ := Subsingleton.elim _ _
                subst ha hb
                simp [bipartitePower_apply, kroneckerMap_apply]
              rw [h1]
              exact isSeparable_kronecker ⟨PosSemidef.one, by simp [trace_one]⟩
                ⟨PosSemidef.one, by simp [trace_one]⟩
            rw [relativeEntropyOfEntanglement_eq_zero_of_isSeparable hsep0]; simp
          | succ k ih =>
            have hs := hsub k 1
            dsimp only at hs
            have h1eq : relativeEntropyOfEntanglement (bipartitePower ρ 1) =
                relativeEntropyOfEntanglement ρ := by
              let eA : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
              let eB : (Fin 1 → β) ≃ β := Equiv.funUnique (Fin 1) β
              rw [← relativeEntropyOfEntanglement_reindex_prodCongr eA eB
                (isDensityMatrix_bipartitePower hρ 1)]
              congr 1; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
              simp [Matrix.reindex_apply, Matrix.submatrix_apply, bipartitePower_apply, eA, eB]
            rw [h1eq] at hs
            push_cast; linarith
        exact h1 t
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have h1e : 0 < 1 - ε := sub_pos.mpr hε1
      have hstep : oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ) ≤
          (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) +
            1 / (t : ℝ)) / (1 - ε) := by
        rw [div_le_iff₀ ht_pos]
        calc
          oneShotDistillableEntanglement ε (bipartitePower ρ t)
            ≤ (relativeEntropyOfEntanglement (bipartitePower ρ t) + 1) / (1 - ε) := hdt
          _ = (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) + 1 / (t : ℝ)) /
                (1 - ε) * (t : ℝ) := by field_simp [ht_pos.ne', h1e.ne']
      refine hstep.trans ?_
      have h1t : (1 : ℝ) / (t : ℝ) ≤ 1 := by
        rw [div_le_one ht_pos]; exact_mod_cast ht
      have hERt : relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) ≤
          relativeEntropyOfEntanglement ρ := by
        rw [div_le_iff₀ ht_pos]; linarith
      exact div_le_div_of_nonneg_right (by linarith) h1e.le
    have hcobdd : IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
        oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) :=
      hbdd_abv.isCoboundedUnder_ge
    have hbdd_blw : IsBoundedUnder (· ≥ ·) Filter.atTop (fun _ : ℕ => (0 : ℝ)) :=
      (tendsto_const_nhds (x := (0 : ℝ))).isBoundedUnder_ge
    have hle := Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun t : ℕ =>
        div_nonneg (oneShotDistillableEntanglement_nonneg hε0.le hε1
          (isDensityMatrix_bipartitePower hρ t)) (Nat.cast_nonneg t))
      hbdd_blw hcobdd
    simpa [Filter.liminf_const] using hle
  -- For every `ε ∈ (0, 1)`, `E_D^∞(ρ) ≤ E_R^∞(ρ) / (1 - ε)`
  have hfor_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      asymptoticDistillableEntanglement ρ ≤
        regularisedRelativeEntropyOfEntanglement ρ / (1 - ε) := by
    intro ε hε
    have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
    have hmem : Filter.liminf (fun t : ℕ =>
        oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop ≤
        regularisedRelativeEntropyOfEntanglement ρ / (1 - ε) := by
      have htend_rhs : Tendsto (fun t : ℕ =>
          (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) + 1 / (t : ℝ)) / (1 - ε))
          Filter.atTop (𝓝 (regularisedRelativeEntropyOfEntanglement ρ / (1 - ε))) := by
        have h1 := tendsto_relativeEntropyOfEntanglement_bipartitePower_div hρ
        have h2 : Tendsto (fun t : ℕ => (1 : ℝ) / (t : ℝ)) Filter.atTop (𝓝 0) := by
          simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [add_zero] using (h1.add h2).div_const (1 - ε)
      have hle_ev : ∀ᶠ t : ℕ in Filter.atTop,
          oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ) ≤
            (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) + 1 / (t : ℝ)) /
              (1 - ε) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have hdt := oneShotDistillableEntanglement_le_div hε.1.le hε.2
          (isDensityMatrix_bipartitePower hρ t)
        rw [div_le_iff₀ ht_pos]
        calc
          oneShotDistillableEntanglement ε (bipartitePower ρ t)
            ≤ (relativeEntropyOfEntanglement (bipartitePower ρ t) + 1) / (1 - ε) := hdt
          _ = (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) + 1 / (t : ℝ)) /
                (1 - ε) * (t : ℝ) := by field_simp [ht_pos.ne', h1e.ne']
      have hbdd_blw : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
          oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) :=
        ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t =>
          div_nonneg (oneShotDistillableEntanglement_nonneg hε.1.le hε.2
            (isDensityMatrix_bipartitePower hρ t)) (Nat.cast_nonneg t))⟩
      calc
        Filter.liminf (fun t : ℕ =>
            oneShotDistillableEntanglement ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop
          ≤ Filter.liminf (fun t : ℕ =>
              (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) + 1 / (t : ℝ)) /
                (1 - ε)) Filter.atTop :=
            Filter.liminf_le_liminf hle_ev hbdd_blw htend_rhs.isCoboundedUnder_ge
        _ = regularisedRelativeEntropyOfEntanglement ρ / (1 - ε) := htend_rhs.liminf_eq
    exact (csInf_le hS_bdd ⟨ε, hε, rfl⟩).trans hmem
  by_contra hlt
  push Not at hlt
  let δ := asymptoticDistillableEntanglement ρ - regularisedRelativeEntropyOfEntanglement ρ
  have hδ : 0 < δ := sub_pos.mpr hlt
  let ε : ℝ := min (1 / 2) (δ / (2 * (regularisedRelativeEntropyOfEntanglement ρ + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := by linarith
  have hbound := hfor_eps ε ⟨hε0, hε1⟩
  have hε_le : ε ≤ δ / (2 * (regularisedRelativeEntropyOfEntanglement ρ + 1)) := min_le_right _ _
  have h1e_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
  have h1e_pos : 0 < 1 - ε := by linarith
  have hdirect : regularisedRelativeEntropyOfEntanglement ρ / (1 - ε) <
      asymptoticDistillableEntanglement ρ := by
    have hpos : 0 < 2 * (regularisedRelativeEntropyOfEntanglement ρ + 1) := by linarith
    have hmul : 2 * (regularisedRelativeEntropyOfEntanglement ρ + 1) * ε ≤ δ := by
      have := (le_div_iff₀ hpos).mp hε_le; linarith
    have hER_eps : regularisedRelativeEntropyOfEntanglement ρ * ε < δ * (1 - ε) := by
      nlinarith
    rw [div_lt_iff₀ h1e_pos]
    dsimp only [δ] at hER_eps
    linarith
  linarith

/-- **Upper extremality** (`main.tex:307, 743`): `E_R^∞(ρ) ≤ E_C^∞(ρ)` for every bipartite state
`ρ`. -/
theorem regularisedRelativeEntropy_le_asymptoticEntanglementCost {α β : Type}
    [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : IsDensityMatrix ρ) :
    regularisedRelativeEntropyOfEntanglement ρ ≤ asymptoticEntanglementCost ρ := by
  have hS_bdd : BddAbove {x : ℝ | ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
      x = Filter.limsup (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop} := by
    refine ⟨(Nat.clog 2 (Fintype.card β) : ℝ) + 1, ?_⟩
    rintro x ⟨ε, ⟨hε0, _⟩, rfl⟩
    have hle_ev : ∀ᶠ t : ℕ in Filter.atTop,
        oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ) ≤
          (Nat.clog 2 (Fintype.card β) : ℝ) + 1 := by
      refine Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩
      have hclog := oneShotEntanglementCost_le_clog hε0.le (isDensityMatrix_bipartitePower hρ t)
      have hcard : Fintype.card (Fin t → β) = (Fintype.card β) ^ t := by simp
      rw [hcard] at hclog
      have hpow : (Fintype.card β) ^ t ≤ 2 ^ (t * Nat.clog 2 (Fintype.card β)) := by
        calc
          (Fintype.card β) ^ t ≤ (2 ^ Nat.clog 2 (Fintype.card β)) ^ t :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (Fintype.card β)) t
          _ = 2 ^ (Nat.clog 2 (Fintype.card β) * t) := (Nat.pow_mul 2 _ t).symm
          _ = 2 ^ (t * Nat.clog 2 (Fintype.card β)) := by rw [mul_comm]
      have hclog_le : Nat.clog 2 ((Fintype.card β) ^ t) ≤ t * Nat.clog 2 (Fintype.card β) :=
        Nat.clog_le_of_le_pow hpow
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hle_real : oneShotEntanglementCost ε (bipartitePower ρ t) ≤
          (t : ℝ) * (Nat.clog 2 (Fintype.card β) : ℝ) :=
        hclog.trans (by exact_mod_cast hclog_le)
      have hdiv : oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ) ≤
          (Nat.clog 2 (Fintype.card β) : ℝ) := by
        rw [div_le_iff₀ ht_pos]; linarith
      linarith
    have hbdd_blw : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t =>
        div_nonneg (oneShotEntanglementCost_nonneg ε _) (Nat.cast_nonneg t))⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) :=
      hbdd_blw.isCoboundedUnder_le
    have hbdd_c : IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun _ : ℕ => (Nat.clog 2 (Fintype.card β) : ℝ) + 1) :=
      (tendsto_const_nhds (x := (Nat.clog 2 (Fintype.card β) : ℝ) + 1)).isBoundedUnder_le
    have hle := Filter.limsup_le_limsup hle_ev hcobdd hbdd_c
    simpa [Filter.limsup_const] using hle
  -- For every `ε ∈ (0, 1]`, `E_R^∞(ρ) - √ε * log₂ |α| ≤ E_C^∞(ρ)`
  have hfor_eps : ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      regularisedRelativeEntropyOfEntanglement ρ -
          Real.sqrt ε * Real.logb 2 (Fintype.card α) ≤
        asymptoticEntanglementCost ρ := by
    intro ε hε
    have hstep : ∀ t : ℕ, 1 ≤ t →
        relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) -
            Real.sqrt ε * Real.logb 2 (Fintype.card α) - 2 / (t : ℝ) ≤
          oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ) := by
      intro t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hER_le_cost :
          relativeEntropyOfEntanglement (bipartitePower ρ t) -
              Real.sqrt ε * ((t : ℝ) * Real.logb 2 (Fintype.card α)) - 2 ≤
            oneShotEntanglementCost ε (bipartitePower ρ t) := by
        rw [oneShotEntanglementCost_eq]
        refine le_csInf (oneShotEntanglementCost_nonempty hε.1.le
          (isDensityMatrix_bipartitePower hρ t)) ?_
        rintro r ⟨n, Γ, rfl, hfid⟩
        have hρt := isDensityMatrix_bipartitePower hρ t
        have hσ := Γ.isDensityMatrix_apply (isDensityMatrix_eprState n)
        have hΔ_le : traceDistance (bipartitePower ρ t) (Γ.apply (eprState n)) ≤ Real.sqrt ε := by
          refine (traceDistance_le_sqrt_one_sub_fidelity hρt hσ).trans ?_
          exact Real.sqrt_le_sqrt hfid
        have hER_σ : relativeEntropyOfEntanglement (Γ.apply (eprState n)) ≤ (n : ℝ) := by
          calc
            relativeEntropyOfEntanglement (Γ.apply (eprState n))
              ≤ relativeEntropyOfEntanglement (eprState n) :=
                Γ.relativeEntropyOfEntanglement_apply_le (isDensityMatrix_eprState n)
            _ = (n : ℝ) := relativeEntropyOfEntanglement_eprState n
        -- Apply Winter's continuity (Lemma 2.15) to `separableStates (Fin t → α) (Fin t → β)`
        have hvar_le : resourceVariation (separableStates (Fin t → α) (Fin t → β)) ≤
            (t : ℝ) * Real.logb 2 (Fintype.card α) := by
          refine resourceVariation_le fun τ τ' hτ hτ' => ?_
          have h1 : relativeEntropyOfResource (separableStates (Fin t → α) (Fin t → β)) τ ≤
              (t : ℝ) * Real.logb 2 (Fintype.card α) := by
            rw [← relativeEntropyOfEntanglement_eq]
            have hl := relativeEntropyOfEntanglement_le_logb_left hτ
            simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hl
            rw [Real.logb_pow] at hl
            exact hl
          have h2 : 0 ≤ relativeEntropyOfResource (separableStates (Fin t → α) (Fin t → β)) τ' :=
            relativeEntropyOfResource_nonneg
              (fun _ h => isDensityMatrix_of_mem_separableStates h) hτ'
          linarith
        have hwin := winter_relativeEntropyOfResource_continuity_of_density
          (F := separableStates (Fin t → α) (Fin t → β))
          (fun _ h => isDensityMatrix_of_mem_separableStates h)
          (convex_separableStates (ι := Fin t → α) (κ := Fin t → β))
          exists_posDef_separable hρt hσ
        rw [← relativeEntropyOfEntanglement_eq, ← relativeEntropyOfEntanglement_eq] at hwin
        have hvar_nn : 0 ≤ resourceVariation (separableStates (Fin t → α) (Fin t → β)) :=
          resourceVariation_nonneg
            (fun _ h => (isDensityMatrix_of_mem_separableStates h).posSemidef)
            ⟨1, fun _ h => by rw [(isDensityMatrix_of_mem_separableStates h).trace_eq_one]; simp⟩
            exists_posDef_separable
        have hdiff := (abs_le.mp hwin).2
        have hmul_var : traceDistance (bipartitePower ρ t) (Γ.apply (eprState n)) *
              resourceVariation (separableStates (Fin t → α) (Fin t → β)) ≤
            Real.sqrt ε * ((t : ℝ) * Real.logb 2 (Fintype.card α)) :=
          mul_le_mul hΔ_le hvar_le hvar_nn (Real.sqrt_nonneg ε)
        linarith
      rw [le_div_iff₀ ht_pos]
      calc
        (relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) -
            Real.sqrt ε * Real.logb 2 (Fintype.card α) - 2 / (t : ℝ)) * (t : ℝ)
          = relativeEntropyOfEntanglement (bipartitePower ρ t) -
              Real.sqrt ε * ((t : ℝ) * Real.logb 2 (Fintype.card α)) - 2 := by
            field_simp [ht_pos.ne']
        _ ≤ oneShotEntanglementCost ε (bipartitePower ρ t) := hER_le_cost
    have htend_lhs : Tendsto (fun t : ℕ =>
        relativeEntropyOfEntanglement (bipartitePower ρ t) / (t : ℝ) -
          Real.sqrt ε * Real.logb 2 (Fintype.card α) - 2 / (t : ℝ)) Filter.atTop
        (𝓝 (regularisedRelativeEntropyOfEntanglement ρ -
          Real.sqrt ε * Real.logb 2 (Fintype.card α))) := by
      have h1 := tendsto_relativeEntropyOfEntanglement_bipartitePower_div hρ
      have h2 : Tendsto (fun t : ℕ => (2 : ℝ) / (t : ℝ)) Filter.atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa [sub_zero] using (h1.sub tendsto_const_nhds).sub h2
    have hbdd_rhs : IsBoundedUnder (· ≤ ·) Filter.atTop (fun t : ℕ =>
        oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) := by
      refine ⟨(Nat.clog 2 (Fintype.card β) : ℝ) + 1,
        Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)⟩
      have hclog := oneShotEntanglementCost_le_clog hε.1.le (isDensityMatrix_bipartitePower hρ t)
      have hcard : Fintype.card (Fin t → β) = (Fintype.card β) ^ t := by simp
      rw [hcard] at hclog
      have hpow : (Fintype.card β) ^ t ≤ 2 ^ (t * Nat.clog 2 (Fintype.card β)) := by
        calc
          (Fintype.card β) ^ t ≤ (2 ^ Nat.clog 2 (Fintype.card β)) ^ t :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) (Fintype.card β)) t
          _ = 2 ^ (Nat.clog 2 (Fintype.card β) * t) := (Nat.pow_mul 2 _ t).symm
          _ = 2 ^ (t * Nat.clog 2 (Fintype.card β)) := by rw [mul_comm]
      have hclog_le : Nat.clog 2 ((Fintype.card β) ^ t) ≤ t * Nat.clog 2 (Fintype.card β) :=
        Nat.clog_le_of_le_pow hpow
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hle_real : oneShotEntanglementCost ε (bipartitePower ρ t) ≤
          (t : ℝ) * (Nat.clog 2 (Fintype.card β) : ℝ) :=
        hclog.trans (by exact_mod_cast hclog_le)
      have hdiv : oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ) ≤
          (Nat.clog 2 (Fintype.card β) : ℝ) := by
        rw [div_le_iff₀ ht_pos]; linarith
      dsimp only
      linarith
    have hls_le : regularisedRelativeEntropyOfEntanglement ρ -
          Real.sqrt ε * Real.logb 2 (Fintype.card α) ≤
        Filter.limsup (fun t : ℕ =>
          oneShotEntanglementCost ε (bipartitePower ρ t) / (t : ℝ)) Filter.atTop := by
      rw [← htend_lhs.limsup_eq]
      exact Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hstep⟩)
        htend_lhs.isCoboundedUnder_le hbdd_rhs
    exact hls_le.trans (le_csSup hS_bdd ⟨ε, hε, rfl⟩)
  by_contra hlt
  push Not at hlt
  let δ := regularisedRelativeEntropyOfEntanglement ρ - asymptoticEntanglementCost ρ
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card α) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  let c := Real.logb 2 (Fintype.card α) + 1
  have hc : 0 < c := by linarith
  let ε : ℝ := min 1 ((δ / (2 * c)) ^ 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (div_pos hδ (by linarith)))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hbound := hfor_eps ε ⟨hε0, hε1⟩
  have hsqrt_le : Real.sqrt ε ≤ δ / (2 * c) := by
    refine (Real.sqrt_le_sqrt (min_le_right _ _)).trans ?_
    rw [Real.sqrt_sq (div_nonneg hδ.le (by linarith))]
  have hmul : Real.sqrt ε * Real.logb 2 (Fintype.card α) ≤ δ / 2 := by
    calc
      Real.sqrt ε * Real.logb 2 (Fintype.card α) ≤ (δ / (2 * c)) * c :=
        mul_le_mul hsqrt_le (by linarith) hlog_nn (div_nonneg hδ.le (by linarith))
      _ = δ / 2 := by field_simp [hc.ne']
  dsimp only [δ] at hmul
  linarith

end AsymptoticMeasuresAndExtremality

end Papers.arxiv_2504_15025
