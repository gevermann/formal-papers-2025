module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14169.Defs
import TauCeti.GroupTheory.Presentation.PowerConjugate.Basic

/-!
# Model Isomorphisms and Parameter-Uniform Finiteness for `arXiv:2508.14169v1`

This module constructs explicit group isomorphisms `equivModelG : GroupG n m ℓ ≃* ModelG n m ℓ`
and `equivModelH : GroupH n m ℓ ≃* ModelH n m ℓ` (for $1 \le n, m$), normal-form commutation
identities on the defining generators, and `Finite` instances on `GroupG n m ℓ` and `GroupH n m ℓ`
for all $n, m, \ell \in \mathbb{N}$ via triangular power-conjugate bounds, all proved under
standard Lean axioms.

## Main declarations

* `toModelG`, `fromModelG`, `equivModelG`: explicit isomorphism `GroupG n m ℓ ≃* ModelG n m ℓ`
  sending $x, y, z$ to `⟨1, 0, 0⟩`, `⟨0, 1, 0⟩`, `⟨0, 0, 1⟩` and `⟨i, j, k⟩` to $x^i y^j z^k$.
* `toModelH`, `fromModelH`, `equivModelH`: explicit isomorphism `GroupH n m ℓ ≃* ModelH n m ℓ`
  sending $a, b, c$ to `⟨1, 0, 0⟩`, `⟨0, 1, 0⟩`, `⟨0, 0, 1⟩` and `⟨i, j, k⟩` to $a^i b^j c^k$.
* `modelG_normal_form_comm`: normal-form conjugation and commutator identities for triples of
  elements satisfying $[y, x] = z$, $[z, x] = z^{-2}$, and $[z, y] = z^{-2}$.
* `finite_groupG`, `finite_groupH`: `Finite` instances for `GroupG n m ℓ` and `GroupH n m ℓ` across
  all parameter triples.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * Section 1 (`main:A`) and Section 3 (`lem:x2y2`): normal forms and faithful realizations of $G$
    and $H$.
  * Section 4 (`lem:normalGH`, `lem:diff`): finite $2$-group structure of $G$ and $H$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14169

section ModelHomomorphisms

/-- Multiplication in `modelGGroup` agrees with `modelGMul`. -/
theorem mul_modelG_apply {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u v : ModelG n m ℓ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    u * v = modelGMul u v := rfl

private lemma pow_eq_of_one_and_step {Γ : Type*} [Group Γ] (g : Γ) (f : ℕ → Γ)
    (h0 : 1 = f 0) (hs : ∀ k : ℕ, f k * g = f (k + 1)) (k : ℕ) :
    g ^ k = f k := by
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [pow_succ, ih, hs]

/-- Powers of `⟨1, 0, 0⟩` in `ModelG n m ℓ`. -/
theorem pow_modelGX {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨1, 0, 0⟩ : ModelG n m ℓ) ^ k = ⟨(k : ZMod (2 ^ n)), 0, 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact pow_eq_of_one_and_step (⟨1, 0, 0⟩ : ModelG n m ℓ) (fun t ↦ ⟨(t : ZMod (2 ^ n)), 0, 0⟩)
    (by change (⟨0, 0, 0⟩ : ModelG n m ℓ) = _; ext <;> simp)
    (fun t ↦ by rw [mul_modelG_apply hn hm]; ext <;> simp) k

/-- Powers of `⟨0, 1, 0⟩` in `ModelG n m ℓ`. -/
theorem pow_modelGY {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨0, 1, 0⟩ : ModelG n m ℓ) ^ k = ⟨0, (k : ZMod (2 ^ m)), 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact pow_eq_of_one_and_step (⟨0, 1, 0⟩ : ModelG n m ℓ) (fun t ↦ ⟨0, (t : ZMod (2 ^ m)), 0⟩)
    (by change (⟨0, 0, 0⟩ : ModelG n m ℓ) = _; ext <;> simp)
    (fun t ↦ by rw [mul_modelG_apply hn hm]; ext <;> simp) k

/-- Powers of `⟨0, 0, 1⟩` in `ModelG n m ℓ`. -/
theorem pow_modelGZ {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨0, 0, 1⟩ : ModelG n m ℓ) ^ k = ⟨0, 0, (k : ZMod (2 ^ ℓ))⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact pow_eq_of_one_and_step (⟨0, 0, 1⟩ : ModelG n m ℓ) (fun t ↦ ⟨0, 0, (t : ZMod (2 ^ ℓ))⟩)
    (by change (⟨0, 0, 0⟩ : ModelG n m ℓ) = _; ext <;> simp)
    (fun t ↦ by rw [mul_modelG_apply hn hm]; ext <;> simp) k

/-- Generator map `Fin 3 → ModelG n m ℓ` sending $0 \mapsto x, 1 \mapsto y, 2 \mapsto z$. -/
def genToModelG (n m ℓ : ℕ) : Fin 3 → ModelG n m ℓ
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨0, 0, 1⟩

/-- Verification that `groupGRels` holds in `ModelG n m ℓ` when $1 \le n, m$. -/
theorem genToModelG_rels {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (r : FreeGroup (Fin 3)) (hr : r ∈ groupGRels n m ℓ) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    FreeGroup.lift (genToModelG n m ℓ) r = 1 := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have h1 : (⟨1, 0, 0⟩ : ModelG n m ℓ) * ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ = ⟨1, 1, 1⟩ := by
    rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm]
    ext <;> simp
  have h2 : (⟨0, 1, 0⟩ : ModelG n m ℓ) * ⟨1, 0, 0⟩ = ⟨1, 1, 1⟩ := by
    rw [mul_modelG_apply hn hm]
    ext <;> simp [parityBit_one hm, parityBit_one hn]
  have h3 : (⟨0, 0, 1⟩ : ModelG n m ℓ) * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩ =
      ⟨1, 0, 0⟩ * ⟨0, 0, 1⟩ := by
    rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm, mul_modelG_apply hn hm]
    ext <;> simp [zmodParitySign_one hn]
    ring
  have h4 : (⟨0, 0, 1⟩ : ModelG n m ℓ) * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩ =
      ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ := by
    rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm, mul_modelG_apply hn hm]
    ext <;> simp [zmodParitySign_one hm]
    ring
  have h2z : (⟨0, 0, 1⟩ : ModelG n m ℓ) ^ 2 = ⟨0, 0, 2⟩ := by
    rw [pow_modelGZ hn hm]; ext <;> simp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genToModelG]
    rw [pow_modelGX hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · simp only [map_pow, FreeGroup.lift_apply_of, genToModelG]
    rw [pow_modelGY hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · simp only [map_pow, FreeGroup.lift_apply_of, genToModelG]
    rw [pow_modelGZ hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelG n m ℓ)
    ext <;> simp
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genToModelG]
    have hyx : (⟨0, 1, 0⟩ : ModelG n m ℓ) * ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ :=
      h2.trans h1.symm
    rw [mul_inv_eq_one, mul_assoc _ _ (⟨1, 0, 0⟩ : ModelG n m ℓ), hyx]
    group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genToModelG]
    rw [h2z]
    calc (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelG n m ℓ)⁻¹ *
          ⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩
        = (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelG n m ℓ)⁻¹ *
          (⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩) := by simp only [mul_assoc]
      _ = (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelG n m ℓ)⁻¹ *
          (⟨1, 0, 0⟩ * ⟨0, 0, 1⟩) := by rw [h3]
      _ = 1 := by group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genToModelG]
    rw [h2z]
    calc (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelG n m ℓ)⁻¹ *
          ⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩
        = (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelG n m ℓ)⁻¹ *
          (⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩) := by simp only [mul_assoc]
      _ = (⟨0, 0, 1⟩ : ModelG n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelG n m ℓ)⁻¹ *
          (⟨0, 1, 0⟩ * ⟨0, 0, 1⟩) := by rw [h4]
      _ = 1 := by group

/-- Group homomorphism `GroupG n m ℓ →* ModelG n m ℓ` when $1 \le n, m$. -/
def toModelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    GroupG n m ℓ →* ModelG n m ℓ :=
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  PresentedGroup.toGroup (genToModelG_rels hn hm)

@[simp, grind =]
theorem toModelG_genX {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelG hn hm (genX n m ℓ) = ⟨1, 0, 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelG_rels hn hm)

@[simp, grind =]
theorem toModelG_genY {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelG hn hm (genY n m ℓ) = ⟨0, 1, 0⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelG_rels hn hm)

@[simp, grind =]
theorem toModelG_genZ {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelG hn hm (genZ n m ℓ) = ⟨0, 0, 1⟩ := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelG_rels hn hm)

private lemma toModelG_of_coords {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : ModelG n m ℓ) :
    toModelG hn hm (genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val *
      genZ n m ℓ ^ u.zExp.val) = u := by
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have hneN : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hneL : 2 ^ ℓ ≠ 0 := pow_ne_zero ℓ (by decide)
  have : NeZero (2 ^ n) := ⟨hneN⟩
  have : NeZero (2 ^ m) := ⟨hneM⟩
  have : NeZero (2 ^ ℓ) := ⟨hneL⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    toModelG_genX hn hm, toModelG_genY hn hm, toModelG_genZ hn hm,
    pow_modelGX hn hm, pow_modelGY hn hm, pow_modelGZ hn hm,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [mul_modelG_apply hn hm, mul_modelG_apply hn hm]
  ext <;> simp

/-- Normal-form conjugation and commutation formulas for elements $x, y, z$ satisfying
$[y, x] = z$, $[z, x] = z^{-2}$, and $[z, y] = z^{-2}$. -/
theorem modelG_normal_form_comm {Γ : Type*} [Group Γ] (x y z : Γ)
    (hyx : paperComm y x = z) (hzx : paperComm z x = (z ^ 2)⁻¹)
    (hzy : paperComm z y = (z ^ 2)⁻¹) :
    (∀ k : ℕ, paperConj z (x ^ k) = if Even k then z else z⁻¹) ∧
    (∀ k : ℕ, paperConj z (y ^ k) = if Even k then z else z⁻¹) ∧
    (∀ i j : ℕ, y ^ j * x ^ i =
      x ^ i * y ^ j * (if Even i ∨ Even j then 1 else z)) := by
  have hcx : paperConj z x = z⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hzx
  have hcy : paperConj z y = z⁻¹ := paperConj_eq_inv_of_paperComm_eq_inv_sq hzy
  have hconj_pow : ∀ g : Γ, paperConj z g = z⁻¹ →
      ∀ k : ℕ, paperConj z (g ^ k) = if Even k then z else z⁻¹ := by
    intro g hg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← paperConj_paperConj, ih]
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte, Nat.even_add_one, not_true_eq_false]
        exact hg
      · simp only [hk, ↓reduceIte, Nat.even_add_one, not_false_eq_true]
        calc g⁻¹ * z⁻¹ * g = (g⁻¹ * z * g)⁻¹ := by group
          _ = (z⁻¹)⁻¹ := by rw [← paperConj_def, hg]
          _ = z := inv_inv z
  have hx2z : Commute (x ^ 2) z := by
    refine Commute.symm_iff.mp ?_
    rw [← paperComm_eq_one_iff_commute]
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hcx
    rw [paperConj_eq_mul_paperComm] at hsq
    exact mul_left_cancel (a := z) (by simpa [mul_one] using hsq.symm)
  have hy2z : Commute (y ^ 2) z := by
    refine Commute.symm_iff.mp ?_
    rw [← paperComm_eq_one_iff_commute]
    have hsq := paperConj_sq_eq_self_of_paperConj_eq_inv hcy
    rw [paperConj_eq_mul_paperComm] at hsq
    exact mul_left_cancel (a := z) (by simpa [mul_one] using hsq.symm)
  have hyx_eq : y * x = x * y * z := by
    rw [← hyx, paperComm_def]
    group
  have hx2y : Commute (x ^ 2) y := by
    rw [Commute, SemiconjBy]
    calc x ^ 2 * y = x * (x * y) := by rw [sq, mul_assoc]
      _ = x * (y * x * z⁻¹) := by
          rw [show x * y = y * x * z⁻¹ from by rw [hyx_eq]; group]
      _ = (x * y) * (x * z⁻¹) := by simp only [mul_assoc]
      _ = (y * x * z⁻¹) * (x * z⁻¹) := by
          rw [show x * y = y * x * z⁻¹ from by rw [hyx_eq]; group]
      _ = y * (x * (z⁻¹ * x) * z⁻¹) := by simp only [mul_assoc]
      _ = y * (x * (x * z) * z⁻¹) := by
          have hzx' : z⁻¹ * x = x * z := by
            have hzx2 : z * x = x * z⁻¹ := by
              calc z * x = x * (x⁻¹ * z * x) := by group
                _ = x * z⁻¹ := by rw [← paperConj_def, hcx]
            calc z⁻¹ * x = x * (x⁻¹ * z⁻¹ * x) := by group
              _ = x * (z * x)⁻¹ * x := by group
              _ = x * (x * z⁻¹)⁻¹ * x := by rw [hzx2]
              _ = x * z := by group
          rw [hzx']
      _ = y * x ^ 2 := by rw [sq]; group
  have hy2x : Commute (y ^ 2) x := by
    rw [Commute, SemiconjBy]
    calc y ^ 2 * x = y * (y * x) := by rw [sq, mul_assoc]
      _ = y * (x * y * z) := by rw [hyx_eq]
      _ = (y * x) * (y * z) := by simp only [mul_assoc]
      _ = (x * y * z) * (y * z) := by rw [hyx_eq]
      _ = x * (y * (z * y) * z) := by simp only [mul_assoc]
      _ = x * (y * (y * z⁻¹) * z) := by
          have hzy2 : z * y = y * z⁻¹ := by
            calc z * y = y * (y⁻¹ * z * y) := by group
              _ = y * z⁻¹ := by rw [← paperConj_def, hcy]
          rw [hzy2]
      _ = x * y ^ 2 := by rw [sq]; group
  refine ⟨hconj_pow x hcx, hconj_pow y hcy, ?_⟩
  intro i j
  rcases Nat.even_or_odd i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hi : Even (a + a) := ⟨a, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hi) h)]
    have hx2_pow : Commute (x ^ (a + a)) y := by
      rw [← two_mul, pow_mul]; exact hx2y.pow_left a
    simpa only [mul_one] using (hx2_pow.pow_right (b + b)).symm.eq
  · have hi : Even (a + a) := ⟨a, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hi) h)]
    have hx2_pow : Commute (x ^ (a + a)) y := by
      rw [← two_mul, pow_mul]; exact hx2y.pow_left a
    simpa only [mul_one] using (hx2_pow.pow_right (2 * b + 1)).symm.eq
  · have hj : Even (b + b) := ⟨b, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hj) h)]
    have hy2_pow : Commute (y ^ (b + b)) x := by
      rw [← two_mul, pow_mul]; exact hy2x.pow_left b
    simpa only [mul_one] using (hy2_pow.pow_right (2 * a + 1)).eq
  · have ho1 : ¬ Even (2 * a + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨a, rfl⟩
    have ho2 : ¬ Even (2 * b + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨b, rfl⟩
    rw [ite_eq_right_iff.mpr (by tauto)]
    have hx2_pow : Commute (x ^ (2 * a)) y := by rw [pow_mul]; exact hx2y.pow_left a
    have hy2_pow : Commute (y ^ (2 * b)) x := by rw [pow_mul]; exact hy2x.pow_left b
    have hxy2 : y ^ (2 * b + 1) * x ^ (2 * a + 1) =
        (y ^ (2 * b) * (y * x)) * x ^ (2 * a) := by
      rw [pow_succ, pow_succ', ← mul_assoc, ← mul_assoc, mul_assoc (y ^ (2 * b)) y x]
    rw [hxy2, hyx_eq]
    have hcz : Commute z (x ^ (2 * a)) := by
      rw [pow_mul]; exact (hx2z.symm).pow_right a
    calc (y ^ (2 * b) * (x * y * z)) * x ^ (2 * a)
        = (y ^ (2 * b) * x) * y * (z * x ^ (2 * a)) := by simp only [mul_assoc]
      _ = (x * y ^ (2 * b)) * y * (x ^ (2 * a) * z) := by rw [hy2_pow.eq, hcz.eq]
      _ = x * (y ^ (2 * b + 1) * x ^ (2 * a)) * z := by rw [pow_succ]; group
      _ = x * (x ^ (2 * a) * y ^ (2 * b + 1)) * z := by
          rw [(hx2_pow.pow_right (2 * b + 1)).symm.eq]
      _ = x ^ (2 * a + 1) * y ^ (2 * b + 1) * z := by rw [pow_succ']; group

/-- Inverse homomorphism `ModelG n m ℓ →* GroupG n m ℓ` when $1 \le n, m$. -/
def fromModelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    ModelG n m ℓ →* GroupG n m ℓ :=
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  { toFun := fun u ↦ genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val *
      genZ n m ℓ ^ u.zExp.val
    map_one' := by
      change genX n m ℓ ^ (0 : ZMod (2 ^ n)).val * genY n m ℓ ^ (0 : ZMod (2 ^ m)).val *
        genZ n m ℓ ^ (0 : ZMod (2 ^ ℓ)).val = 1
      simp
    map_mul' := fun u v ↦ by
      have hneN : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
      have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
      have hneL : 2 ^ ℓ ≠ 0 := pow_ne_zero ℓ (by decide)
      have : NeZero (2 ^ n) := ⟨hneN⟩
      have : NeZero (2 ^ m) := ⟨hneM⟩
      have : NeZero (2 ^ ℓ) := ⟨hneL⟩
      have ⟨hcxp, hcyp, hyxp⟩ := modelG_normal_form_comm (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
        (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
      have hmodpow : ∀ (g : GroupG n m ℓ) (k : ℕ), g ^ (2 ^ k) = 1 →
          ∀ (a b : ZMod (2 ^ k)), g ^ (a + b).val = g ^ a.val * g ^ b.val := by
        intro g k hg a b
        have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
        rw [ZMod.val_add]
        have hdiv : (a.val + b.val) % 2 ^ k + 2 ^ k * ((a.val + b.val) / 2 ^ k) =
            a.val + b.val := Nat.mod_add_div _ _
        conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, hg, one_pow, mul_one]
      have hinv_z : ∀ a : ZMod (2 ^ ℓ), (genZ n m ℓ ^ a.val)⁻¹ = genZ n m ℓ ^ (-a).val := by
        intro a
        rw [inv_eq_iff_mul_eq_one, ← pow_add]
        by_cases ha : a = 0
        · subst ha; simp
        · have : NeZero a := ⟨ha⟩
          rw [ZMod.val_neg_of_ne_zero]
          have hsum : a.val + (2 ^ ℓ - a.val) = 2 ^ ℓ := by
            have := ZMod.val_lt a; omega
          rw [hsum, genZ_pow]
      have hpow_zx : ∀ (a : ZMod (2 ^ ℓ)) (k : ℕ),
          genZ n m ℓ ^ a.val * genX n m ℓ ^ k =
            genX n m ℓ ^ k * genZ n m ℓ ^ (if Even k then a else -a).val := by
        intro a k
        have hconj : paperConj (genZ n m ℓ ^ a.val) (genX n m ℓ ^ k) =
            genZ n m ℓ ^ (if Even k then a else -a).val := by
          rw [paperConj_pow, hcxp k]
          split_ifs
          · rfl
          · rw [inv_pow, hinv_z]
        calc genZ n m ℓ ^ a.val * genX n m ℓ ^ k
            = genX n m ℓ ^ k * paperConj (genZ n m ℓ ^ a.val) (genX n m ℓ ^ k) := by
              rw [paperConj_def]; group
          _ = genX n m ℓ ^ k * genZ n m ℓ ^ (if Even k then a else -a).val := by
              rw [hconj]
      have hpow_zy : ∀ (a : ZMod (2 ^ ℓ)) (k : ℕ),
          genZ n m ℓ ^ a.val * genY n m ℓ ^ k =
            genY n m ℓ ^ k * genZ n m ℓ ^ (if Even k then a else -a).val := by
        intro a k
        have hconj : paperConj (genZ n m ℓ ^ a.val) (genY n m ℓ ^ k) =
            genZ n m ℓ ^ (if Even k then a else -a).val := by
          rw [paperConj_pow, hcyp k]
          split_ifs
          · rfl
          · rw [inv_pow, hinv_z]
        calc genZ n m ℓ ^ a.val * genY n m ℓ ^ k
            = genY n m ℓ ^ k * paperConj (genZ n m ℓ ^ a.val) (genY n m ℓ ^ k) := by
              rw [paperConj_def]; group
          _ = genY n m ℓ ^ k * genZ n m ℓ ^ (if Even k then a else -a).val := by
              rw [hconj]
      have hz_sign_zmod : ∀ (k : ℕ) (e : ZMod (2 ^ k)) (a : ZMod (2 ^ ℓ)),
          genZ n m ℓ ^ ((if Even e.val then a else -a).val) =
            genZ n m ℓ ^ (zmodParitySign k ℓ e * a).val := by
        intro k e a
        split_ifs with he
        · have hs : zmodParitySign k ℓ e = 1 := by simp [zmodParitySign_def, he]
          rw [hs, one_mul]
        · have hs : zmodParitySign k ℓ e = -1 := by simp [zmodParitySign_def, he]
          rw [hs, neg_one_mul]
      have hz_one_eq : genZ n m ℓ ^ (1 : ZMod (2 ^ ℓ)).val = genZ n m ℓ := by
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          have hz1 : genZ n m 0 = 1 := by simpa using genZ_pow n m 0
          simp [hz1]
        · have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
          have h1 : 1 < 2 ^ ℓ :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hℓpos)
          have : Fact (1 < 2 ^ ℓ) := ⟨h1⟩
          rw [ZMod.val_one, pow_one]
      have hbit_zmod : ∀ (u1 : ZMod (2 ^ m)) (v1 : ZMod (2 ^ n)),
          (if Even v1.val ∨ Even u1.val then (1 : GroupG n m ℓ) else genZ n m ℓ) =
            genZ n m ℓ ^ (parityBit m ℓ u1 * parityBit n ℓ v1).val := by
        intro u1 v1
        by_cases hv : Even v1.val <;> by_cases hu : Even u1.val
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by
            simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hv) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by
            simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hv) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by
            simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hu) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 1 := by
            simp [parityBit_def, hu, hv]
          rw [ite_eq_right_iff.mpr (by tauto), hb, hz_one_eq]
      change (genX n m ℓ ^ (modelGMul u v).xExp.val * genY n m ℓ ^ (modelGMul u v).yExp.val *
          genZ n m ℓ ^ (modelGMul u v).zExp.val) =
        (genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val * genZ n m ℓ ^ u.zExp.val) *
        (genX n m ℓ ^ v.xExp.val * genY n m ℓ ^ v.yExp.val * genZ n m ℓ ^ v.zExp.val)
      have hlhs : genX n m ℓ ^ (modelGMul u v).xExp.val *
            genY n m ℓ ^ (modelGMul u v).yExp.val *
            genZ n m ℓ ^ (modelGMul u v).zExp.val =
          genX n m ℓ ^ u.xExp.val * genX n m ℓ ^ v.xExp.val *
          genY n m ℓ ^ u.yExp.val * genY n m ℓ ^ v.yExp.val *
          (genZ n m ℓ ^ (zmodParitySign m ℓ v.yExp *
            (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp)).val *
           genZ n m ℓ ^ (zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp).val *
           genZ n m ℓ ^ v.zExp.val) := by
        simp only [modelGMul_xExp, modelGMul_yExp, modelGMul_zExp]
        rw [hmodpow (genX n m ℓ) n (genX_pow n m ℓ),
          hmodpow (genY n m ℓ) m (genY_pow n m ℓ),
          hmodpow (genZ n m ℓ) ℓ (genZ_pow n m ℓ),
          hmodpow (genZ n m ℓ) ℓ (genZ_pow n m ℓ)]
        simp only [mul_assoc]
      rw [hlhs]
      symm
      calc (genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val * genZ n m ℓ ^ u.zExp.val) *
            (genX n m ℓ ^ v.xExp.val * genY n m ℓ ^ v.yExp.val * genZ n m ℓ ^ v.zExp.val)
          = genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val *
              (genZ n m ℓ ^ u.zExp.val * genX n m ℓ ^ v.xExp.val) *
              genY n m ℓ ^ v.yExp.val * genZ n m ℓ ^ v.zExp.val := by
              simp only [mul_assoc]
        _ = genX n m ℓ ^ u.xExp.val *
              (genY n m ℓ ^ u.yExp.val * genX n m ℓ ^ v.xExp.val) *
              (genZ n m ℓ ^ (zmodParitySign n ℓ v.xExp * u.zExp).val *
                genY n m ℓ ^ v.yExp.val) * genZ n m ℓ ^ v.zExp.val := by
              rw [hpow_zx, hz_sign_zmod]; simp only [mul_assoc]
        _ = genX n m ℓ ^ u.xExp.val *
              (genX n m ℓ ^ v.xExp.val * genY n m ℓ ^ u.yExp.val *
                genZ n m ℓ ^ (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp).val) *
              (genY n m ℓ ^ v.yExp.val *
                genZ n m ℓ ^ (zmodParitySign m ℓ v.yExp *
                  (zmodParitySign n ℓ v.xExp * u.zExp)).val) *
              genZ n m ℓ ^ v.zExp.val := by
              rw [hyxp, hbit_zmod, hpow_zy, hz_sign_zmod]
        _ = genX n m ℓ ^ u.xExp.val * genX n m ℓ ^ v.xExp.val *
              genY n m ℓ ^ u.yExp.val *
              (genZ n m ℓ ^ (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp).val *
                genY n m ℓ ^ v.yExp.val) *
              genZ n m ℓ ^ (zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp).val *
              genZ n m ℓ ^ v.zExp.val := by
              have hmul : zmodParitySign m ℓ v.yExp * (zmodParitySign n ℓ v.xExp * u.zExp) =
                  zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp := by ring
              rw [hmul]; simp only [mul_assoc]
        _ = genX n m ℓ ^ u.xExp.val * genX n m ℓ ^ v.xExp.val *
              genY n m ℓ ^ u.yExp.val * genY n m ℓ ^ v.yExp.val *
              (genZ n m ℓ ^ (zmodParitySign m ℓ v.yExp *
                (parityBit m ℓ u.yExp * parityBit n ℓ v.xExp)).val *
               genZ n m ℓ ^ (zmodParitySign n ℓ v.xExp * zmodParitySign m ℓ v.yExp * u.zExp).val *
               genZ n m ℓ ^ v.zExp.val) := by
              rw [hpow_zy, hz_sign_zmod]; simp only [mul_assoc] }

/-- Explicit group isomorphism `GroupG n m ℓ ≃* ModelG n m ℓ` when $1 \le n, m$. -/
def equivModelG {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    GroupG n m ℓ ≃* ModelG n m ℓ :=
  let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  { toFun := toModelG hn hm
    invFun := fromModelG hn hm
    left_inv := fun g ↦ by
      have h1 : (fromModelG hn hm).comp (toModelG hn hm) = MonoidHom.id (GroupG n m ℓ) := by
        apply PresentedGroup.ext
        intro i
        have happly : ∀ u : ModelG n m ℓ, (fromModelG hn hm) u =
            genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val * genZ n m ℓ ^ u.zExp.val :=
          fun _ ↦ rfl
        fin_cases i
        · change (fromModelG hn hm) ((toModelG hn hm) (genX n m ℓ)) = genX n m ℓ
          rw [toModelG_genX, happly]
          have h1n : (1 : ZMod (2 ^ n)).val = 1 := by
            have hlt : 1 < 2 ^ n :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
            have : Fact (1 < 2 ^ n) := ⟨hlt⟩
            exact ZMod.val_one (2 ^ n)
          simp [h1n]
        · change (fromModelG hn hm) ((toModelG hn hm) (genY n m ℓ)) = genY n m ℓ
          rw [toModelG_genY, happly]
          have h1m : (1 : ZMod (2 ^ m)).val = 1 := by
            have hlt : 1 < 2 ^ m :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
            have : Fact (1 < 2 ^ m) := ⟨hlt⟩
            exact ZMod.val_one (2 ^ m)
          simp [h1m]
        · change (fromModelG hn hm) ((toModelG hn hm) (genZ n m ℓ)) = genZ n m ℓ
          rw [toModelG_genZ, happly]
          by_cases hℓ0 : ℓ = 0
          · subst hℓ0
            have hz1 : genZ n m 0 = 1 := by simpa using genZ_pow n m 0
            simp [hz1]
          · have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
            have hlt : 1 < 2 ^ ℓ :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hℓpos)
            have : Fact (1 < 2 ^ ℓ) := ⟨hlt⟩
            simp [ZMod.val_one]
      exact DFunLike.congr_fun h1 g
    right_inv := fun u ↦ by
      change (toModelG hn hm) (genX n m ℓ ^ u.xExp.val * genY n m ℓ ^ u.yExp.val *
        genZ n m ℓ ^ u.zExp.val) = u
      exact toModelG_of_coords hn hm u
    map_mul' := (toModelG hn hm).map_mul }

@[simp, grind =]
theorem equivModelG_genX {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelG hn hm (genX n m ℓ) = ⟨1, 0, 0⟩ :=
  toModelG_genX hn hm

@[simp, grind =]
theorem equivModelG_genY {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelG hn hm (genY n m ℓ) = ⟨0, 1, 0⟩ :=
  toModelG_genY hn hm

@[simp, grind =]
theorem equivModelG_genZ {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelG hn hm (genZ n m ℓ) = ⟨0, 0, 1⟩ :=
  toModelG_genZ hn hm

@[simp, grind =]
theorem fromModelG_mk {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j : ZMod (2 ^ m)) (k : ZMod (2 ^ ℓ)) :
    fromModelG hn hm ⟨i, j, k⟩ =
      genX n m ℓ ^ i.val * genY n m ℓ ^ j.val * genZ n m ℓ ^ k.val := rfl

theorem equivModelG_symm_mk {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j : ZMod (2 ^ m)) (k : ZMod (2 ^ ℓ)) :
    let _ := modelGGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (equivModelG hn hm).symm ⟨i, j, k⟩ =
      genX n m ℓ ^ i.val * genY n m ℓ ^ j.val * genZ n m ℓ ^ k.val := rfl

/-- Multiplication in `modelHGroup` agrees with `modelHMul`. -/
theorem mul_modelH_apply {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u v : ModelH n m ℓ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    u * v = modelHMul u v := rfl

/-- Powers of `⟨1, 0, 0⟩` in `ModelH n m ℓ`. -/
theorem pow_modelHA {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨1, 0, 0⟩ : ModelH n m ℓ) ^ k = ⟨(k : ZMod (2 ^ n)), 0, 0⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact pow_eq_of_one_and_step (⟨1, 0, 0⟩ : ModelH n m ℓ) (fun t ↦ ⟨(t : ZMod (2 ^ n)), 0, 0⟩)
    (by change (⟨0, 0, 0⟩ : ModelH n m ℓ) = _; ext <;> simp)
    (fun t ↦ by rw [mul_modelH_apply hn hm]; ext <;> simp) k

/-- Powers of `⟨0, 1, 0⟩` in `ModelH n m ℓ` up to $2^m$. -/
theorem pow_modelHB_lt {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {k : ℕ} (hk : k ≤ 2 ^ m) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨0, 1, 0⟩ : ModelH n m ℓ) ^ k =
      if k < 2 ^ m then ⟨0, (k : ZMod (2 ^ m)), 0⟩ else ⟨(2 ^ m : ZMod (2 ^ n)), 0, 0⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have : NeZero (2 ^ m) := ⟨hneM⟩
  have h1m : 1 < 2 ^ m := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
  have : Fact (1 < 2 ^ m) := ⟨h1m⟩
  induction k with
  | zero =>
    have h0 : (0 : ℕ) < 2 ^ m := Nat.pos_of_ne_zero hneM
    simp only [h0, ↓reduceIte, pow_zero]
    change (⟨0, 0, 0⟩ : ModelH n m ℓ) = _
    ext <;> simp
  | succ k ih =>
    dsimp only
    have hk_lt : k < 2 ^ m := by omega
    have ihk : (⟨0, 1, 0⟩ : ModelH n m ℓ) ^ k = ⟨0, (k : ZMod (2 ^ m)), 0⟩ := by
      have h := ih (by omega)
      dsimp only at h
      rwa [ite_eq_left_iff.mpr fun hc ↦ absurd hk_lt hc] at h
    rw [pow_succ, ihk, mul_modelH_apply hn hm]
    have hkval : ((k : ZMod (2 ^ m)).val) = k := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt hk_lt
    by_cases hsucc : k + 1 < 2 ^ m
    · simp only [hsucc, ↓reduceIte]
      ext
      · simp [modelHCarry_def, hkval, ZMod.val_one]
        have : ¬ 2 ^ m ≤ k + 1 := by omega
        simp [this]
      · simp
      · simp
    · have hkeq : k + 1 = 2 ^ m := by omega
      simp only [hsucc, ↓reduceIte]
      ext
      · simp [modelHCarry_def, hkval, ZMod.val_one]
        have : 2 ^ m ≤ k + 1 := by omega
        simp [this]
      · simp only [modelHMul_bExp]
        rw [← Nat.cast_one, ← Nat.cast_add, hkeq, ZMod.natCast_self]
      · simp

/-- Powers of `⟨0, 0, 1⟩` in `ModelH n m ℓ`. -/
theorem pow_modelHC {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (⟨0, 0, 1⟩ : ModelH n m ℓ) ^ k = ⟨0, 0, (k : ZMod (2 ^ ℓ))⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact pow_eq_of_one_and_step (⟨0, 0, 1⟩ : ModelH n m ℓ) (fun t ↦ ⟨0, 0, (t : ZMod (2 ^ ℓ))⟩)
    (by change (⟨0, 0, 0⟩ : ModelH n m ℓ) = _; ext <;> simp)
    (fun t ↦ by rw [mul_modelH_apply hn hm]; ext <;> simp) k

/-- Generator map `Fin 3 → ModelH n m ℓ` sending $0 \mapsto a, 1 \mapsto b, 2 \mapsto c$. -/
def genToModelH (n m ℓ : ℕ) : Fin 3 → ModelH n m ℓ
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨0, 0, 1⟩

/-- Verification that `groupHRels` holds in `ModelH n m ℓ` when $1 \le n, m$. -/
theorem genToModelH_rels {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (r : FreeGroup (Fin 3)) (hr : r ∈ groupHRels n m ℓ) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    FreeGroup.lift (genToModelH n m ℓ) r = 1 := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have h1 : (⟨1, 0, 0⟩ : ModelH n m ℓ) * ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ = ⟨1, 1, 1⟩ := by
    rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm]
    ext <;> simp
  have h2 : (⟨0, 1, 0⟩ : ModelH n m ℓ) * ⟨1, 0, 0⟩ = ⟨1, 1, 1⟩ := by
    rw [mul_modelH_apply hn hm]
    ext <;> simp [parityBit_one hm, parityBit_one hn]
  have h3 : (⟨0, 0, 1⟩ : ModelH n m ℓ) * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩ =
      ⟨1, 0, 0⟩ * ⟨0, 0, 1⟩ := by
    rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm, mul_modelH_apply hn hm]
    ext <;> simp [zmodParitySign_one hn]
    ring
  have h4 : (⟨0, 0, 1⟩ : ModelH n m ℓ) * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩ =
      ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ := by
    rw [mul_modelH_apply hn hm, mul_modelH_apply hn hm, mul_modelH_apply hn hm]
    ext <;> simp [zmodParitySign_one hm]
    ring
  have h2c : (⟨0, 0, 1⟩ : ModelH n m ℓ) ^ 2 = ⟨0, 0, 2⟩ := by
    rw [pow_modelHC hn hm]; ext <;> simp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [map_pow, FreeGroup.lift_apply_of, genToModelH]
    rw [pow_modelHA hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelH n m ℓ)
    ext <;> simp
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genToModelH]
    rw [pow_modelHB_lt hn hm (le_refl _), pow_modelHA hn hm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
    have heq : (⟨(2 ^ m : ZMod (2 ^ n)), 0, 0⟩ : ModelH n m ℓ) =
        ⟨((2 ^ m : ℕ) : ZMod (2 ^ n)), 0, 0⟩ := by push_cast; rfl
    rw [heq, mul_inv_cancel]
  · simp only [map_pow, FreeGroup.lift_apply_of, genToModelH]
    rw [pow_modelHC hn hm]
    change _ = (⟨0, 0, 0⟩ : ModelH n m ℓ)
    ext <;> simp
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, genToModelH]
    have hba : (⟨0, 1, 0⟩ : ModelH n m ℓ) * ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 1⟩ :=
      h2.trans h1.symm
    rw [mul_inv_eq_one, mul_assoc _ _ (⟨1, 0, 0⟩ : ModelH n m ℓ), hba]
    group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genToModelH]
    rw [h2c]
    calc (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelH n m ℓ)⁻¹ *
          ⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩
        = (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelH n m ℓ)⁻¹ *
          (⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ * ⟨0, 0, 2⟩) := by simp only [mul_assoc]
      _ = (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨1, 0, 0⟩ : ModelH n m ℓ)⁻¹ *
          (⟨1, 0, 0⟩ * ⟨0, 0, 1⟩) := by rw [h3]
      _ = 1 := by group
  · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, genToModelH]
    rw [h2c]
    calc (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelH n m ℓ)⁻¹ *
          ⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩
        = (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelH n m ℓ)⁻¹ *
          (⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ * ⟨0, 0, 2⟩) := by simp only [mul_assoc]
      _ = (⟨0, 0, 1⟩ : ModelH n m ℓ)⁻¹ * (⟨0, 1, 0⟩ : ModelH n m ℓ)⁻¹ *
          (⟨0, 1, 0⟩ * ⟨0, 0, 1⟩) := by rw [h4]
      _ = 1 := by group

/-- Group homomorphism `GroupH n m ℓ →* ModelH n m ℓ` when $1 \le n, m$. -/
def toModelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    GroupH n m ℓ →* ModelH n m ℓ :=
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  PresentedGroup.toGroup (genToModelH_rels hn hm)

@[simp, grind =]
theorem toModelH_genA {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelH hn hm (genA n m ℓ) = ⟨1, 0, 0⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelH_rels hn hm)

@[simp, grind =]
theorem toModelH_genB {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelH hn hm (genB n m ℓ) = ⟨0, 1, 0⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelH_rels hn hm)

@[simp, grind =]
theorem toModelH_genC {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    toModelH hn hm (genC n m ℓ) = ⟨0, 0, 1⟩ := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  exact PresentedGroup.toGroup.of (genToModelH_rels hn hm)

private lemma toModelH_of_coords {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u : ModelH n m ℓ) :
    toModelH hn hm (genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val *
      genC n m ℓ ^ u.cExp.val) = u := by
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  have hneN : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have hneL : 2 ^ ℓ ≠ 0 := pow_ne_zero ℓ (by decide)
  have : NeZero (2 ^ n) := ⟨hneN⟩
  have : NeZero (2 ^ m) := ⟨hneM⟩
  have : NeZero (2 ^ ℓ) := ⟨hneL⟩
  have hblt : u.bExp.val < 2 ^ m := ZMod.val_lt u.bExp
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    toModelH_genA hn hm, toModelH_genB hn hm, toModelH_genC hn hm,
    pow_modelHA hn hm, pow_modelHB_lt hn hm (le_of_lt hblt),
    ite_eq_left_iff.mpr (fun h ↦ absurd hblt h),
    pow_modelHC hn hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    mul_modelH_apply hn hm, mul_modelH_apply hn hm]
  ext <;> simp

/-- Inverse homomorphism `ModelH n m ℓ →* GroupH n m ℓ` when $1 \le n, m$. -/
def fromModelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    ModelH n m ℓ →* GroupH n m ℓ :=
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  { toFun := fun u ↦ genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val *
      genC n m ℓ ^ u.cExp.val
    map_one' := by
      change genA n m ℓ ^ (0 : ZMod (2 ^ n)).val * genB n m ℓ ^ (0 : ZMod (2 ^ m)).val *
        genC n m ℓ ^ (0 : ZMod (2 ^ ℓ)).val = 1
      simp
    map_mul' := fun u v ↦ by
      have hneN : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
      have hneM : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
      have hneL : 2 ^ ℓ ≠ 0 := pow_ne_zero ℓ (by decide)
      have : NeZero (2 ^ n) := ⟨hneN⟩
      have : NeZero (2 ^ m) := ⟨hneM⟩
      have : NeZero (2 ^ ℓ) := ⟨hneL⟩
      have ⟨hcap, hcbp, hbap⟩ := modelG_normal_form_comm (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
        (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
      have hmodpow_a : ∀ (x y : ZMod (2 ^ n)),
          genA n m ℓ ^ (x + y).val = genA n m ℓ ^ x.val * genA n m ℓ ^ y.val := by
        intro x y
        rw [ZMod.val_add]
        have hdiv : (x.val + y.val) % 2 ^ n + 2 ^ n * ((x.val + y.val) / 2 ^ n) =
            x.val + y.val := Nat.mod_add_div _ _
        conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, genA_pow, one_pow, mul_one]
      have hmodpow_c : ∀ (x y : ZMod (2 ^ ℓ)),
          genC n m ℓ ^ (x + y).val = genC n m ℓ ^ x.val * genC n m ℓ ^ y.val := by
        intro x y
        rw [ZMod.val_add]
        have hdiv : (x.val + y.val) % 2 ^ ℓ + 2 ^ ℓ * ((x.val + y.val) / 2 ^ ℓ) =
            x.val + y.val := Nat.mod_add_div _ _
        conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, genC_pow, one_pow, mul_one]
      have hmodpow_b : ∀ (j j' : ZMod (2 ^ m)),
          genA n m ℓ ^ (modelHCarry n m j j').val * genB n m ℓ ^ (j + j').val =
            genB n m ℓ ^ j.val * genB n m ℓ ^ j'.val := by
        intro j j'
        have hj := ZMod.val_lt j
        have hj' := ZMod.val_lt j'
        rw [ZMod.val_add]
        by_cases hsum : 2 ^ m ≤ j.val + j'.val
        · have hmod : (j.val + j'.val) % 2 ^ m = j.val + j'.val - 2 ^ m := by
            rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt]; omega
          have hc : modelHCarry n m j j' = ((2 ^ m : ℕ) : ZMod (2 ^ n)) := by
            simp [modelHCarry_def, hsum]
          rw [hc, hmod, ZMod.val_natCast]
          have hdiv : 2 ^ m = (2 ^ m) % (2 ^ n) + (2 ^ n) * ((2 ^ m) / (2 ^ n)) :=
            (Nat.mod_add_div (2 ^ m) (2 ^ n)).symm
          have hapow : genA n m ℓ ^ ((2 ^ m) % 2 ^ n) = genA n m ℓ ^ (2 ^ m) := by
            conv_rhs => rw [hdiv, pow_add, pow_mul, genA_pow, one_pow, mul_one]
          rw [hapow, ← genB_pow n m ℓ, ← pow_add, ← pow_add]
          congr 1; omega
        · have hmod : (j.val + j'.val) % 2 ^ m = j.val + j'.val := Nat.mod_eq_of_lt (by omega)
          have hc : modelHCarry n m j j' = 0 := by simp [modelHCarry_def, hsum]
          rw [hc, hmod, ZMod.val_zero, pow_zero, one_mul, pow_add]
      have hinv_c : ∀ c1 : ZMod (2 ^ ℓ), (genC n m ℓ ^ c1.val)⁻¹ = genC n m ℓ ^ (-c1).val := by
        intro c1
        rw [inv_eq_iff_mul_eq_one, ← pow_add]
        by_cases hc : c1 = 0
        · subst hc; simp
        · have : NeZero c1 := ⟨hc⟩
          rw [ZMod.val_neg_of_ne_zero]
          have hsum : c1.val + (2 ^ ℓ - c1.val) = 2 ^ ℓ := by
            have := ZMod.val_lt c1; omega
          rw [hsum, genC_pow]
      have hpow_ca : ∀ (c1 : ZMod (2 ^ ℓ)) (k : ℕ),
          genC n m ℓ ^ c1.val * genA n m ℓ ^ k =
            genA n m ℓ ^ k * genC n m ℓ ^ (if Even k then c1 else -c1).val := by
        intro c1 k
        have hconj : paperConj (genC n m ℓ ^ c1.val) (genA n m ℓ ^ k) =
            genC n m ℓ ^ (if Even k then c1 else -c1).val := by
          rw [paperConj_pow, hcap k]
          split_ifs
          · rfl
          · rw [inv_pow, hinv_c]
        calc genC n m ℓ ^ c1.val * genA n m ℓ ^ k
            = genA n m ℓ ^ k * paperConj (genC n m ℓ ^ c1.val) (genA n m ℓ ^ k) := by
              rw [paperConj_def]; group
          _ = genA n m ℓ ^ k * genC n m ℓ ^ (if Even k then c1 else -c1).val := by
              rw [hconj]
      have hpow_cb : ∀ (c1 : ZMod (2 ^ ℓ)) (k : ℕ),
          genC n m ℓ ^ c1.val * genB n m ℓ ^ k =
            genB n m ℓ ^ k * genC n m ℓ ^ (if Even k then c1 else -c1).val := by
        intro c1 k
        have hconj : paperConj (genC n m ℓ ^ c1.val) (genB n m ℓ ^ k) =
            genC n m ℓ ^ (if Even k then c1 else -c1).val := by
          rw [paperConj_pow, hcbp k]
          split_ifs
          · rfl
          · rw [inv_pow, hinv_c]
        calc genC n m ℓ ^ c1.val * genB n m ℓ ^ k
            = genB n m ℓ ^ k * paperConj (genC n m ℓ ^ c1.val) (genB n m ℓ ^ k) := by
              rw [paperConj_def]; group
          _ = genB n m ℓ ^ k * genC n m ℓ ^ (if Even k then c1 else -c1).val := by
              rw [hconj]
      have hcz_sign : ∀ (k : ℕ) (e : ZMod (2 ^ k)) (a : ZMod (2 ^ ℓ)),
          genC n m ℓ ^ ((if Even e.val then a else -a).val) =
            genC n m ℓ ^ (zmodParitySign k ℓ e * a).val := by
        intro k e a
        split_ifs with he
        · have hs : zmodParitySign k ℓ e = 1 := by simp [zmodParitySign_def, he]
          rw [hs, one_mul]
        · have hs : zmodParitySign k ℓ e = -1 := by simp [zmodParitySign_def, he]
          rw [hs, neg_one_mul]
      have hc_one_eq : genC n m ℓ ^ (1 : ZMod (2 ^ ℓ)).val = genC n m ℓ := by
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0
          have hz1 : genC n m 0 = 1 := by simpa using genC_pow n m 0
          simp [hz1]
        · have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
          have h1 : 1 < 2 ^ ℓ :=
            lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hℓpos)
          have : Fact (1 < 2 ^ ℓ) := ⟨h1⟩
          rw [ZMod.val_one, pow_one]
      have hbit_zmod : ∀ (u1 : ZMod (2 ^ m)) (v1 : ZMod (2 ^ n)),
          (if Even v1.val ∨ Even u1.val then (1 : GroupH n m ℓ) else genC n m ℓ) =
            genC n m ℓ ^ (parityBit m ℓ u1 * parityBit n ℓ v1).val := by
        intro u1 v1
        by_cases hv : Even v1.val <;> by_cases hu : Even u1.val
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hv) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hv) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 0 := by simp [parityBit_def, hu, hv]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hu) h), hb, ZMod.val_zero, pow_zero]
        · have hb : parityBit m ℓ u1 * parityBit n ℓ v1 = 1 := by simp [parityBit_def, hu, hv]
          rw [ite_eq_right_iff.mpr (by tauto), hb, hc_one_eq]
      change (genA n m ℓ ^ (modelHMul u v).aExp.val * genB n m ℓ ^ (modelHMul u v).bExp.val *
          genC n m ℓ ^ (modelHMul u v).cExp.val) =
        (genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val * genC n m ℓ ^ u.cExp.val) *
        (genA n m ℓ ^ v.aExp.val * genB n m ℓ ^ v.bExp.val * genC n m ℓ ^ v.cExp.val)
      have hlhs : genA n m ℓ ^ (modelHMul u v).aExp.val *
            genB n m ℓ ^ (modelHMul u v).bExp.val *
            genC n m ℓ ^ (modelHMul u v).cExp.val =
          genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val *
          genA n m ℓ ^ (modelHCarry n m u.bExp v.bExp).val *
          genB n m ℓ ^ (u.bExp + v.bExp).val *
          (genC n m ℓ ^ (zmodParitySign m ℓ v.bExp *
            (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp)).val *
           genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp).val *
           genC n m ℓ ^ v.cExp.val) := by
        simp only [modelHMul_aExp, modelHMul_bExp, modelHMul_cExp]
        rw [hmodpow_a, hmodpow_a, hmodpow_c, hmodpow_c]
      rw [hlhs]
      have hreorder :
          genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val *
            genA n m ℓ ^ (modelHCarry n m u.bExp v.bExp).val *
            genB n m ℓ ^ (u.bExp + v.bExp).val *
            (genC n m ℓ ^ (zmodParitySign m ℓ v.bExp *
              (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp)).val *
             genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp).val *
             genC n m ℓ ^ v.cExp.val) =
          genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val *
            (genB n m ℓ ^ u.bExp.val * genB n m ℓ ^ v.bExp.val) *
            (genC n m ℓ ^ (zmodParitySign m ℓ v.bExp *
              (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp)).val *
             genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp).val *
             genC n m ℓ ^ v.cExp.val) := by
        congr 1
        rw [mul_assoc (genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val)
          (genA n m ℓ ^ (modelHCarry n m u.bExp v.bExp).val)
          (genB n m ℓ ^ (u.bExp + v.bExp).val),
          hmodpow_b u.bExp v.bExp]
      rw [hreorder]
      symm
      calc (genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val * genC n m ℓ ^ u.cExp.val) *
            (genA n m ℓ ^ v.aExp.val * genB n m ℓ ^ v.bExp.val * genC n m ℓ ^ v.cExp.val)
          = genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val *
              (genC n m ℓ ^ u.cExp.val * genA n m ℓ ^ v.aExp.val) *
              genB n m ℓ ^ v.bExp.val * genC n m ℓ ^ v.cExp.val := by
              simp only [mul_assoc]
        _ = genA n m ℓ ^ u.aExp.val *
              (genB n m ℓ ^ u.bExp.val * genA n m ℓ ^ v.aExp.val) *
              (genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * u.cExp).val *
                genB n m ℓ ^ v.bExp.val) * genC n m ℓ ^ v.cExp.val := by
              rw [hpow_ca, hcz_sign]; simp only [mul_assoc]
        _ = genA n m ℓ ^ u.aExp.val *
              (genA n m ℓ ^ v.aExp.val * genB n m ℓ ^ u.bExp.val *
                genC n m ℓ ^ (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp).val) *
              (genB n m ℓ ^ v.bExp.val *
                genC n m ℓ ^ (zmodParitySign m ℓ v.bExp *
                  (zmodParitySign n ℓ v.aExp * u.cExp)).val) *
              genC n m ℓ ^ v.cExp.val := by
              rw [hbap, hbit_zmod, hpow_cb, hcz_sign]
        _ = genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val *
              genB n m ℓ ^ u.bExp.val *
              (genC n m ℓ ^ (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp).val *
                genB n m ℓ ^ v.bExp.val) *
              genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp).val *
              genC n m ℓ ^ v.cExp.val := by
              have hmul : zmodParitySign m ℓ v.bExp * (zmodParitySign n ℓ v.aExp * u.cExp) =
                  zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp := by ring
              rw [hmul]; simp only [mul_assoc]
        _ = genA n m ℓ ^ u.aExp.val * genA n m ℓ ^ v.aExp.val *
              (genB n m ℓ ^ u.bExp.val * genB n m ℓ ^ v.bExp.val) *
              (genC n m ℓ ^ (zmodParitySign m ℓ v.bExp *
                (parityBit m ℓ u.bExp * parityBit n ℓ v.aExp)).val *
               genC n m ℓ ^ (zmodParitySign n ℓ v.aExp * zmodParitySign m ℓ v.bExp * u.cExp).val *
               genC n m ℓ ^ v.cExp.val) := by
              rw [hpow_cb, hcz_sign]; simp only [mul_assoc] }

/-- Explicit group isomorphism `GroupH n m ℓ ≃* ModelH n m ℓ` when $1 \le n, m$. -/
def equivModelH {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    GroupH n m ℓ ≃* ModelH n m ℓ :=
  let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
  { toFun := toModelH hn hm
    invFun := fromModelH hn hm
    left_inv := fun g ↦ by
      have h1 : (fromModelH hn hm).comp (toModelH hn hm) = MonoidHom.id (GroupH n m ℓ) := by
        apply PresentedGroup.ext
        intro i
        have happly : ∀ u : ModelH n m ℓ, (fromModelH hn hm) u =
            genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val * genC n m ℓ ^ u.cExp.val :=
          fun _ ↦ rfl
        fin_cases i
        · change (fromModelH hn hm) ((toModelH hn hm) (genA n m ℓ)) = genA n m ℓ
          rw [toModelH_genA, happly]
          have h1n : (1 : ZMod (2 ^ n)).val = 1 := by
            have hlt : 1 < 2 ^ n :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hn)
            have : Fact (1 < 2 ^ n) := ⟨hlt⟩
            exact ZMod.val_one (2 ^ n)
          simp [h1n]
        · change (fromModelH hn hm) ((toModelH hn hm) (genB n m ℓ)) = genB n m ℓ
          rw [toModelH_genB, happly]
          have h1m : (1 : ZMod (2 ^ m)).val = 1 := by
            have hlt : 1 < 2 ^ m :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
            have : Fact (1 < 2 ^ m) := ⟨hlt⟩
            exact ZMod.val_one (2 ^ m)
          simp [h1m]
        · change (fromModelH hn hm) ((toModelH hn hm) (genC n m ℓ)) = genC n m ℓ
          rw [toModelH_genC, happly]
          by_cases hℓ0 : ℓ = 0
          · subst hℓ0
            have hz1 : genC n m 0 = 1 := by simpa using genC_pow n m 0
            simp [hz1]
          · have hℓpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
            have hlt : 1 < 2 ^ ℓ :=
              lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hℓpos)
            have : Fact (1 < 2 ^ ℓ) := ⟨hlt⟩
            simp [ZMod.val_one]
      exact DFunLike.congr_fun h1 g
    right_inv := fun u ↦ by
      change (toModelH hn hm) (genA n m ℓ ^ u.aExp.val * genB n m ℓ ^ u.bExp.val *
        genC n m ℓ ^ u.cExp.val) = u
      exact toModelH_of_coords hn hm u
    map_mul' := (toModelH hn hm).map_mul }

@[simp, grind =]
theorem equivModelH_genA {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelH hn hm (genA n m ℓ) = ⟨1, 0, 0⟩ :=
  toModelH_genA hn hm

@[simp, grind =]
theorem equivModelH_genB {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelH hn hm (genB n m ℓ) = ⟨0, 1, 0⟩ :=
  toModelH_genB hn hm

@[simp, grind =]
theorem equivModelH_genC {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    equivModelH hn hm (genC n m ℓ) = ⟨0, 0, 1⟩ :=
  toModelH_genC hn hm

@[simp, grind =]
theorem fromModelH_mk {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j : ZMod (2 ^ m)) (k : ZMod (2 ^ ℓ)) :
    fromModelH hn hm ⟨i, j, k⟩ =
      genA n m ℓ ^ i.val * genB n m ℓ ^ j.val * genC n m ℓ ^ k.val := rfl

theorem equivModelH_symm_mk {n m ℓ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (i : ZMod (2 ^ n)) (j : ZMod (2 ^ m)) (k : ZMod (2 ^ ℓ)) :
    let _ := modelHGroup (n := n) (m := m) (ℓ := ℓ) hn hm
    (equivModelH hn hm).symm ⟨i, j, k⟩ =
      genA n m ℓ ^ i.val * genB n m ℓ ^ j.val * genC n m ℓ ^ k.val := rfl

end ModelHomomorphisms

section UnconditionalFiniteness

private lemma left_conj_of_paper_rels {Γ : Type*} [Group Γ] (x y z : Γ)
    (hyx : paperComm y x = z) (hzx : paperComm z x = (z ^ 2)⁻¹)
    (hzy : paperComm z y = (z ^ 2)⁻¹) :
    x * y * x⁻¹ = y * z ∧ x * z * x⁻¹ = z⁻¹ ∧ y * z * y⁻¹ = z⁻¹ := by
  have hcx := paperConj_eq_inv_of_paperComm_eq_inv_sq hzx
  have hcy := paperConj_eq_inv_of_paperComm_eq_inv_sq hzy
  have hzx_left : x * z * x⁻¹ = z⁻¹ := by
    simpa [paperConj_def] using paperConj_inv_eq_inv_of_paperConj_eq_inv hcx
  have hzy_left : y * z * y⁻¹ = z⁻¹ := by
    simpa [paperConj_def] using paperConj_inv_eq_inv_of_paperConj_eq_inv hcy
  have hyx_eq : y * x = x * y * z := by rw [← hyx, paperComm_def]; group
  have hzx_eq : z * x = x * z⁻¹ := by
    calc z * x = x * (x⁻¹ * z * x) := by group
      _ = x * z⁻¹ := by rw [← paperConj_def, hcx]
  refine ⟨?_, hzx_left, hzy_left⟩
  apply mul_right_cancel (b := x)
  calc x * y * x⁻¹ * x = x * y := by group
    _ = (x * y * z) * z⁻¹ := by group
    _ = (y * x) * z⁻¹ := by rw [hyx_eq]
    _ = y * (x * z⁻¹) := by group
    _ = y * (z * x) := by rw [hzx_eq]
    _ = (y * z) * x := by group

/-- Unconditional `Finite (GroupG n m ℓ)` instance for all $n, m, \ell \in \mathbb{N}$
via `TauCeti.finite_closure_of_power_conjugate` on `[x, y, z]`. -/
instance finite_groupG (n m ℓ : ℕ) : Finite (GroupG n m ℓ) := by
  let x : Fin 3 → GroupG n m ℓ := ![genX n m ℓ, genY n m ℓ, genZ n m ℓ]
  let m0 : Fin 3 → ℕ := ![2 ^ n, 2 ^ m, 2 ^ ℓ]
  have hm : ∀ i, 0 < m0 i := fun i ↦ by fin_cases i <;> exact pow_pos (by decide) _
  have hpow : ∀ i : Fin 3, x i ^ m0 i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i
    fin_cases i
    · change genX n m ℓ ^ (2 ^ n) ∈ TauCeti.generatorSuffix x 1
      rw [genX_pow]; exact Subgroup.one_mem _
    · change genY n m ℓ ^ (2 ^ m) ∈ TauCeti.generatorSuffix x 2
      rw [genY_pow]; exact Subgroup.one_mem _
    · change genZ n m ℓ ^ (2 ^ ℓ) ∈ TauCeti.generatorSuffix x 3
      rw [genZ_pow]; exact Subgroup.one_mem _
  obtain ⟨hxy, hxz, hyz⟩ := left_conj_of_paper_rels (genX n m ℓ) (genY n m ℓ) (genZ n m ℓ)
    (paperComm_genY_genX n m ℓ) (paperComm_genZ_genX n m ℓ) (paperComm_genZ_genY n m ℓ)
  have hconj : ∀ i j : Fin 3, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i j hij
    have hz1 : genZ n m ℓ ∈ TauCeti.generatorSuffix x 1 :=
      TauCeti.apply_mem_generatorSuffix x 2 (by decide)
    have hy1 : genY n m ℓ ∈ TauCeti.generatorSuffix x 1 :=
      TauCeti.apply_mem_generatorSuffix x 1 (by decide)
    have hz2 : genZ n m ℓ ∈ TauCeti.generatorSuffix x 2 :=
      TauCeti.apply_mem_generatorSuffix x 2 (by decide)
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change genX n m ℓ * genY n m ℓ * (genX n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 1
      rw [hxy]; exact Subgroup.mul_mem _ hy1 hz1
    · change genX n m ℓ * genZ n m ℓ * (genX n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 1
      rw [hxz]; exact Subgroup.inv_mem _ hz1
    · change genY n m ℓ * genZ n m ℓ * (genY n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 2
      rw [hyz]; exact Subgroup.inv_mem _ hz2
  have hfin := TauCeti.finite_closure_of_power_conjugate x m0 hm hpow hconj
  have htop : Subgroup.closure (Set.range x) = ⊤ := by
    rw [← closure_groupG_eq_top n m ℓ]
    congr 1
    ext g
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, x]
    tauto
  rw [htop] at hfin
  exact (Equiv.finite_iff (Subgroup.topEquiv (G := GroupG n m ℓ)).toEquiv).mp hfin

/-- Unconditional `Finite (GroupH n m ℓ)` instance for all $n, m, \ell \in \mathbb{N}$
via `TauCeti.finite_closure_of_power_conjugate` on `[a, b, c]`. -/
instance finite_groupH (n m ℓ : ℕ) : Finite (GroupH n m ℓ) := by
  let x : Fin 3 → GroupH n m ℓ := ![genA n m ℓ, genB n m ℓ, genC n m ℓ]
  let m0 : Fin 3 → ℕ := ![2 ^ n, 2 ^ (n + m), 2 ^ ℓ]
  have hm : ∀ i, 0 < m0 i := fun i ↦ by fin_cases i <;> exact pow_pos (by decide) _
  have hpow : ∀ i : Fin 3, x i ^ m0 i ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i
    fin_cases i
    · change genA n m ℓ ^ (2 ^ n) ∈ TauCeti.generatorSuffix x 1
      rw [genA_pow]; exact Subgroup.one_mem _
    · change genB n m ℓ ^ (2 ^ (n + m)) ∈ TauCeti.generatorSuffix x 2
      have hbpow : genB n m ℓ ^ (2 ^ (n + m)) = 1 := by
        rw [add_comm, pow_add, pow_mul, genB_pow, ← pow_mul, ← pow_add, add_comm,
          pow_add, pow_mul, genA_pow, one_pow]
      rw [hbpow]; exact Subgroup.one_mem _
    · change genC n m ℓ ^ (2 ^ ℓ) ∈ TauCeti.generatorSuffix x 3
      rw [genC_pow]; exact Subgroup.one_mem _
  obtain ⟨hab, hac, hbc⟩ := left_conj_of_paper_rels (genA n m ℓ) (genB n m ℓ) (genC n m ℓ)
    (paperComm_genB_genA n m ℓ) (paperComm_genC_genA n m ℓ) (paperComm_genC_genB n m ℓ)
  have hconj : ∀ i j : Fin 3, i < j →
      x i * x j * (x i)⁻¹ ∈ TauCeti.generatorSuffix x ((i : ℕ) + 1) := by
    intro i j hij
    have hc1 : genC n m ℓ ∈ TauCeti.generatorSuffix x 1 :=
      TauCeti.apply_mem_generatorSuffix x 2 (by decide)
    have hb1 : genB n m ℓ ∈ TauCeti.generatorSuffix x 1 :=
      TauCeti.apply_mem_generatorSuffix x 1 (by decide)
    have hc2 : genC n m ℓ ∈ TauCeti.generatorSuffix x 2 :=
      TauCeti.apply_mem_generatorSuffix x 2 (by decide)
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · change genA n m ℓ * genB n m ℓ * (genA n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 1
      rw [hab]; exact Subgroup.mul_mem _ hb1 hc1
    · change genA n m ℓ * genC n m ℓ * (genA n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 1
      rw [hac]; exact Subgroup.inv_mem _ hc1
    · change genB n m ℓ * genC n m ℓ * (genB n m ℓ)⁻¹ ∈ TauCeti.generatorSuffix x 2
      rw [hbc]; exact Subgroup.inv_mem _ hc2
  have hfin := TauCeti.finite_closure_of_power_conjugate x m0 hm hpow hconj
  have htop : Subgroup.closure (Set.range x) = ⊤ := by
    rw [← closure_groupH_eq_top n m ℓ]
    congr 1
    ext g
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff, x]
    tauto
  rw [htop] at hfin
  exact (Equiv.finite_iff (Subgroup.topEquiv (G := GroupH n m ℓ)).toEquiv).mp hfin

end UnconditionalFiniteness

end Papers.arxiv_2508_14169
