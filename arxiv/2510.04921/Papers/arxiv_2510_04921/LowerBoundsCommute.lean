module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.LowerBoundsHelpers
import Mathlib.Tactic.LinearCombination

/-!
# Generalized CNOT Commutation and Layer Telescoping

This module establishes the commutation characterization and basis-change conjugation of
generalized CNOT gates `C(P, Q)` to `CZ`, together with the canonical decomposition and
layer-telescoping lemma for layered circuits over `generalizedCliffordGateSet`, supporting
Section 4.3 (`LowerBounds`) of Cleve–Ding–Schaeffer (`arXiv:2510.04921`).
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Part 2: Basis-change conjugation and commutation of generalized CNOT gates -/

/-- `czPlaced a b h` has the same unitary matrix as `placeTwo (generalizedCnot .Z .Z) a b h`. -/
private theorem czPlaced_matrix_eq_placeTwo_genZ {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (czPlaced a b h).matrix = (placeTwo (generalizedCnot .Z .Z) a b h).matrix := by
  apply Subtype.ext; ext y x
  rw [czPlaced_matrix_apply, placeTwo_matrix_apply, generalizedCnot_Z_Z, czGate_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [ite_eq_right hyx]
    have hnot : ¬((∀ j, j ≠ a → j ≠ b → y j = x j) ∧
        (fun i : Fin 2 => y (if i = 0 then a else b)) =
        (fun i : Fin 2 => x (if i = 0 then a else b))) := by
      rintro ⟨hoff, hon⟩; apply hyx; funext j
      by_cases hja : j = a
      · subst hja; simpa using congrFun hon 0
      · by_cases hjb : j = b
        · subst hjb; simpa using congrFun hon 1
        · exact hoff j hja hjb
    by_cases h1 : ∀ j, j ≠ a → j ≠ b → y j = x j
    · have h2 : (fun i : Fin 2 => y (if i = 0 then a else b)) ≠
          (fun i : Fin 2 => x (if i = 0 then a else b)) := fun hc => hnot ⟨h1, hc⟩
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

private theorem sum_fin1_bool' (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  congr 1

/-- Conjugating `p.matrix` (lifted to `Fin 1 → Bool`) by `axisToZ p` yields `pauliZ`. -/
private theorem axisToZ_conj_pauliAxis (p : PauliAxis) (y x : Bool) :
    (∑ a : Bool, ∑ b : Bool,
      ((axisToZ p : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y) (fun _ => a)) *
        p.matrix a b *
        ((axisToZ p : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ (fun _ => b) (fun _ => x))) =
      pauliZ y x := by
  have hsqrt2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  cases p with
  | Z =>
    simp only [axisToZ_Z, PauliAxis.matrix_Z, Fintype.sum_bool, Matrix.one_apply, pauliZ_apply,
      OneMemClass.coe_one, conjTranspose_one, funext_iff, Fin.forall_fin_one]
    cases y <;> cases x <;> simp
  | X =>
    simp only [axisToZ_X, conjTranspose_apply, Fintype.sum_bool, PauliAxis.matrix_X,
      Gate.hadamard_apply, pauliX_apply, pauliZ_apply]
    cases y <;> cases x <;>
      simp only [Bool.and_true, Bool.and_false, Bool.and_self, Bool.false_eq_true,
        Bool.true_eq_false, Bool.not_true, Bool.not_false, ↓reduceIte, Complex.ofReal_inv,
        star_inv₀, star_neg, RCLike.star_def, Complex.conj_ofReal, neg_mul, mul_neg, one_mul,
        mul_one, zero_mul, mul_zero, neg_zero, zero_add, add_zero]
    · ring_nf; rw [hsqrt2]; norm_num
    · ring
    · ring
    · ring_nf; rw [hsqrt2]; norm_num
  | Y =>
    have hSinv : phaseS⁻¹.val = phaseS.valᴴ := star_eq_conjTranspose _
    simp only [axisToZ_Y, Submonoid.coe_mul, hSinv, Matrix.mul_apply, conjTranspose_apply,
      sum_fin1_bool', Fintype.sum_bool, PauliAxis.matrix_Y, Gate.hadamard_apply, phaseS_apply,
      pauliY_apply, pauliZ_apply]
    cases y <;> cases x <;> simp
    · ring_nf; rw [hsqrt2, Complex.I_sq]; norm_num
    · ring
    · ring
    · ring_nf; rw [hsqrt2, Complex.I_sq]; norm_num

/-- Conjugating `generalizedCnot p q` on `(a, b)` by `axisToZ p` on `a` and `axisToZ q` on `b`
produces `czPlaced a b h`. -/
private theorem singleQubitLayer_conj_generalizedCnot {n : ℕ}
    (axis : Fin n → PauliAxis) {a b : Fin n} (h : a ≠ b) :
    (singleQubitLayer fun q => axisToZ (axis q)).matrix.val *
      (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val *
      (singleQubitLayer fun q => axisToZ (axis q)).matrix.valᴴ =
      (czPlaced a b h).matrix.val := by
  have h1q_apply : ∀ (f : Fin n → Gate 1) (y x : Fin n → Bool),
      (singleQubitLayer f).matrix.val y x =
        ∏ q : Fin n, (f q).val (fun _ => y q) (fun _ => x q) := by
    intro f y x
    have haux : ∀ L : List (Fin n), L.Nodup →
        (Circuit.matrix (L.map fun q => placeOne (f q) q)).val y x =
          if ∀ q, q ∉ L → y q = x q then
            ∏ q ∈ L.toFinset, (f q).val (fun _ => y q) (fun _ => x q)
          else 0 := by
      intro L hL
      induction L generalizing y x with
      | nil =>
        simp only [List.map_nil, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
          List.not_mem_nil, not_false_eq_true, forall_const, List.toFinset_nil, Finset.prod_empty]
        exact if_congr ⟨fun h q => congrFun h q, funext⟩ rfl rfl
      | cons r rs ih =>
        rcases List.nodup_cons.mp hL with ⟨hr, hrs⟩
        simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
        let z₀ : Fin n → Bool := Function.update x r (y r)
        have hsum : ∀ z : Fin n → Bool,
            (Circuit.matrix (rs.map fun q => placeOne (f q) q)).val y z *
              (placeOne (f r) r).matrix.val z x =
            if z = z₀ then
              (Circuit.matrix (rs.map fun q => placeOne (f q) q)).val y z₀ *
                (placeOne (f r) r).matrix.val z₀ x
            else 0 := by
          intro z
          by_cases hz : z = z₀
          · simp [hz]
          · rw [ite_eq_right hz]
            rw [ih y z hrs, placeOne_matrix_apply]
            by_cases h1 : ∀ q, q ∉ rs → y q = z q
            · by_cases h2 : ∀ q, q ≠ r → z q = x q
              · exfalso; apply hz; funext q
                by_cases hqr : q = r
                · subst hqr; simp [z₀, (h1 q hr).symm]
                · simp [z₀, hqr, h2 q hqr]
              · simp [h2]
            · simp [h1]
        rw [Finset.sum_congr rfl fun z _ => hsum z, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ _)]
        rw [ih y z₀ hrs, placeOne_matrix_apply]
        have hz0_off : ∀ q, q ≠ r → z₀ q = x q := fun q hqr => Function.update_of_ne hqr _ _
        have hz0_r : z₀ r = y r := Function.update_self r (y r) x
        have hcond : (∀ q, q ∉ rs → y q = z₀ q) ↔ (∀ q, q ∉ r :: rs → y q = x q) := by
          constructor
          · intro h q hq
            have hqr : q ≠ r := fun heq => hq (heq ▸ List.mem_cons_self)
            have hqrs : q ∉ rs := fun hm => hq (List.mem_cons_of_mem r hm)
            rw [h q hqrs, hz0_off q hqr]
          · intro h q hq
            by_cases hqr : q = r
            · subst hqr; exact hz0_r.symm
            · rw [hz0_off q hqr]; exact h q (by simp [hqr, hq])
        rw [ite_eq_left hz0_off, hz0_r, List.toFinset_cons,
          Finset.prod_insert (show r ∉ rs.toFinset by simpa using hr)]
        by_cases hc : ∀ q, q ∉ r :: rs → y q = x q
        · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqr : q ≠ r := fun heq => hr (heq ▸ List.mem_toFinset.mp hq)
          rw [hz0_off q hqr]
        · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc, zero_mul]
    have h := haux (List.finRange n) (List.nodup_finRange n)
    have htoFinset : (List.finRange n).toFinset = Finset.univ := by ext q; simp
    rw [singleQubitLayer_eq]
    simpa [htoFinset] using h
  have hunit : ∀ (q : Fin n) (u v : Bool),
      ∑ w : Bool,
        (axisToZ (axis q)).val (fun _ => u) (fun _ => w) *
        (axisToZ (axis q)).valᴴ (fun _ => w) (fun _ => v) =
      if u = v then 1 else 0 := by
    intro q u v
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (axisToZ (axis q)).2)
      (fun _ => u)) (fun _ => v)
    rw [Matrix.mul_apply, sum_fin1_bool', star_eq_conjTranspose] at h1
    rw [Fintype.sum_bool, add_comm]
    simpa [Matrix.one_apply, funext_iff] using h1
  let f : Fin n → Gate 1 := fun q => axisToZ (axis q)
  have hplace_single : ∀ (q₀ : Fin n) (G : Gate 1),
      (placeOne G q₀).matrix = (singleQubitLayer fun q => if q = q₀ then G else 1).matrix := by
    intro q₀ G
    apply Subtype.ext; ext y x; rw [h1q_apply, placeOne_matrix_apply]
    by_cases hoff : ∀ k, k ≠ q₀ → y k = x k
    · rw [ite_eq_left hoff, Finset.prod_eq_single q₀]
      · simp
      · intro k _ hk; simp [hk, hoff k hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right hoff]; push Not at hoff
      rcases hoff with ⟨k, hkq, hne⟩
      symm; apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hkq, funext_iff, hne]
  have hU_split : (singleQubitLayer f).matrix =
      (singleQubitLayer fun q => if q = a ∨ q = b then 1 else f q).matrix *
      (placeOne (f a) a).matrix * (placeOne (f b) b).matrix := by
    rw [hplace_single a (f a), hplace_single b (f b), singleQubitLayer_matrix_mul,
      singleQubitLayer_matrix_mul]
    apply congrArg (fun g => (singleQubitLayer g).matrix); funext q
    by_cases hqa : q = a
    · subst hqa; simp [h]
    · by_cases hqb : q = b
      · subst hqb; simp [hqa]
      · simp [hqa, hqb]
  have hcomm_off : Commute
      (singleQubitLayer fun q => if q = a ∨ q = b then 1 else f q).matrix
      (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix := by
    have haux : ∀ L : List (Fin n),
        Commute (Circuit.matrix (L.map fun q => placeOne (if q = a ∨ q = b then 1 else f q) q))
          (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix := by
      intro L; induction L with
      | nil => simp [Commute.one_left]
      | cons r rs ih =>
        simp only [List.map_cons, Circuit.matrix_cons]
        refine ih.mul_left ?_
        by_cases hr : r = a ∨ r = b
        · simp [hr, placeOne_matrix_one, Commute.one_left]
        · push Not at hr
          refine PlacedGate.commute_of_disjoint _ _ fun i j => ?_
          rw [placeOne_wires]
          rcases j with ⟨jv, hjv⟩
          have hj2 : jv < 2 := placeTwo_arity _ _ _ _ ▸ hjv
          interval_cases jv
          · rw [placeTwo_wires_zero]; exact hr.1
          · rw [placeTwo_wires_one]; exact hr.2
    rw [singleQubitLayer_eq]
    exact haux (List.finRange n)
  let Uoff := (singleQubitLayer fun q => if q = a ∨ q = b then 1 else f q).matrix
  let Uab := (placeOne (f a) a).matrix * (placeOne (f b) b).matrix
  have hconj_ab : (singleQubitLayer f).matrix.val *
      (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val *
      (singleQubitLayer f).matrix.valᴴ =
      Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val * Uab.valᴴ := by
    have hU : (singleQubitLayer f).matrix = Uoff * Uab := by
      rw [hU_split, mul_assoc]
    rw [hU, Submonoid.coe_mul, conjTranspose_mul]
    have hc : Uoff.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val =
        (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val * Uoff.val :=
      congrArg Subtype.val hcomm_off.eq
    have hcomm_Uab : Uoff.val * Uab.val = Uab.val * Uoff.val := by
      have : Commute Uoff Uab := by
        have h1 : Uoff * (placeOne (f a) a).matrix = (placeOne (f a) a).matrix * Uoff := by
          rw [hplace_single a (f a), singleQubitLayer_matrix_mul, singleQubitLayer_matrix_mul]
          apply congrArg (fun g => (singleQubitLayer g).matrix); funext q
          by_cases hqa : q = a <;> by_cases hqb : q = b <;> simp [hqa, hqb]
        have h2 : Uoff * (placeOne (f b) b).matrix = (placeOne (f b) b).matrix * Uoff := by
          rw [hplace_single b (f b), singleQubitLayer_matrix_mul, singleQubitLayer_matrix_mul]
          apply congrArg (fun g => (singleQubitLayer g).matrix); funext q
          by_cases hqa : q = a <;> by_cases hqb : q = b <;> simp [hqa, hqb]
        exact Commute.mul_right h1 h2
      exact congrArg Subtype.val this.eq
    calc Uoff.val * Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val *
          (Uab.valᴴ * Uoff.valᴴ)
        = Uab.val * (Uoff.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val) *
            Uab.valᴴ * Uoff.valᴴ := by
          rw [hcomm_Uab]; simp only [Matrix.mul_assoc]
      _ = Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val *
            (Uoff.val * Uab.valᴴ) * Uoff.valᴴ := by
          rw [hc]; simp only [Matrix.mul_assoc]
      _ = Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val *
            Uab.valᴴ * (Uoff.val * Uoff.valᴴ) := by
          have hcomm_H : Uoff.val * Uab.valᴴ = Uab.valᴴ * Uoff.val := by
            calc Uoff.val * Uab.valᴴ
                = Uab.valᴴ * (Uab.val * Uoff.val) * Uab.valᴴ := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc Uab.valᴴ Uab.val, ← star_eq_conjTranspose,
                    Matrix.mem_unitaryGroup_iff'.mp Uab.2, Matrix.one_mul]
              _ = Uab.valᴴ * Uoff.val * (Uab.val * Uab.valᴴ) := by
                  rw [← hcomm_Uab]; simp only [Matrix.mul_assoc]
              _ = Uab.valᴴ * Uoff.val := by
                  rw [← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp Uab.2,
                    Matrix.mul_one]
          rw [hcomm_H]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← star_eq_conjTranspose Uoff.val, Matrix.mem_unitaryGroup_iff.mp Uoff.2,
            Matrix.mul_one]
  rw [hconj_ab]
  have hUab_apply : ∀ y x : Fin n → Bool,
      Uab.val y x =
        if ∀ k, k ≠ a → k ≠ b → y k = x k then
          (f a).val (fun _ => y a) (fun _ => x a) * (f b).val (fun _ => y b) (fun _ => x b)
        else 0 := by
    intro y x
    simp only [Uab, Submonoid.coe_mul, Matrix.mul_apply, placeOne_matrix_apply]
    let z₀ : Fin n → Bool := Function.update x b (y b)
    rw [Finset.sum_eq_single z₀]
    · have hz0_b : z₀ b = y b := Function.update_self b (y b) x
      have hz0_off : ∀ k, k ≠ b → z₀ k = x k := fun k hk => Function.update_of_ne hk _ _
      have hz0_a : z₀ a = x a := hz0_off a h
      have hcond : (∀ k, k ≠ a → y k = z₀ k) ↔ (∀ k, k ≠ a → k ≠ b → y k = x k) := by
        constructor
        · intro hc k hka hkb; rw [hc k hka, hz0_off k hkb]
        · intro hc k hka; by_cases hkb : k = b
          · subst hkb; exact hz0_b.symm
          · rw [hz0_off k hkb]; exact hc k hka hkb
      rw [ite_eq_left hz0_off, hz0_a, hz0_b]
      by_cases hc : ∀ k, k ≠ a → k ≠ b → y k = x k
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h' => hc (hcond.mp h')), ite_eq_right hc, zero_mul]
    · intro z _ hz
      by_cases h1 : ∀ k, k ≠ a → y k = z k
      · by_cases h2 : ∀ k, k ≠ b → z k = x k
        · exfalso; apply hz; funext k
          by_cases hkb : k = b
          · subst hkb; simp [z₀, (h1 k h.symm).symm]
          · simp [z₀, hkb, h2 k hkb]
        · simp [h2]
      · simp [h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [czPlaced_matrix_eq_placeTwo_genZ]
  ext y x
  rw [placeTwo_matrix_apply, Matrix.mul_apply]
  by_cases hoff : ∀ k, k ≠ a → k ≠ b → y k = x k
  · rw [ite_eq_left hoff]
    let mk2 : Bool → Bool → (Fin n → Bool) := fun s t =>
      Function.update (Function.update x a s) b t
    have hmk2_a : ∀ s t, mk2 s t a = s := fun s t => by
      simp [mk2, Function.update_of_ne h]
    have hmk2_b : ∀ s t, mk2 s t b = t := fun s t => by simp [mk2]
    have hmk2_off : ∀ s t k, k ≠ a → k ≠ b → mk2 s t k = x k := fun s t k hka hkb => by
      simp [mk2, Function.update_of_ne hkb, Function.update_of_ne hka]
    have hsum_restrict : ∀ (F : (Fin n → Bool) → ℂ),
        (∀ w, ¬(∀ k, k ≠ a → k ≠ b → w k = x k) → F w = 0) →
        ∑ w : Fin n → Bool, F w = ∑ s : Bool, ∑ t : Bool, F (mk2 s t) := by
      intro F hF
      let S : Finset (Fin n → Bool) :=
        Finset.univ.filter fun w => ∀ k, k ≠ a → k ≠ b → w k = x k
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw =>
        hF w (by simpa [S] using hw))]
      let e2 : Bool × Bool ≃ S :=
        { toFun := fun p => ⟨mk2 p.1 p.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk2_off p.1 p.2⟩⟩
          invFun := fun w => (w.1 a, w.1 b)
          left_inv := fun ⟨s, t⟩ => Prod.ext (hmk2_a s t) (hmk2_b s t)
          right_inv := fun ⟨w, hw⟩ => Subtype.ext (by
            funext k; dsimp only
            by_cases hkb : k = b
            · subst hkb; exact hmk2_b _ _
            · by_cases hka : k = a
              · subst hka; exact hmk2_a _ _
              · rw [hmk2_off _ _ k hka hkb]
                exact ((Finset.mem_filter.mp hw).2 k hka hkb).symm) }
      rw [← Finset.sum_coe_sort S F, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
      rfl
    have houter : ∀ v : Fin n → Bool,
        ¬(∀ k, k ≠ a → k ≠ b → v k = x k) →
        (Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val) y v *
          Uab.valᴴ v x = 0 := by
      intro v hv
      have hH : Uab.valᴴ v x = 0 := by
        rw [conjTranspose_apply, hUab_apply]
        have hv' : ¬(∀ k, k ≠ a → k ≠ b → x k = v k) := fun hc =>
          hv fun k ha hb => (hc k ha hb).symm
        simp [hv']
      rw [hH, mul_zero]
    rw [hsum_restrict _ houter]
    have hinner : ∀ (s₂ t₂ : Bool),
        (Uab.val * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val) y
          (mk2 s₂ t₂) =
        ∑ s₁ : Bool, ∑ t₁ : Bool,
          (f a).val (fun _ => y a) (fun _ => s₁) * (f b).val (fun _ => y b) (fun _ => t₁) *
          (generalizedCnot (axis a) (axis b)).val
            (fun i => if i = 0 then s₁ else t₁) (fun i => if i = 0 then s₂ else t₂) := by
      intro s₂ t₂
      rw [Matrix.mul_apply, hsum_restrict]
      · refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun t₁ _ => ?_
        rw [hUab_apply, placeTwo_matrix_apply]
        have h1 : ∀ k, k ≠ a → k ≠ b → y k = mk2 s₁ t₁ k := fun k ha hb => by
          rw [hmk2_off s₁ t₁ k ha hb]; exact hoff k ha hb
        have h2 : ∀ k, k ≠ a → k ≠ b → mk2 s₁ t₁ k = mk2 s₂ t₂ k := fun k ha hb => by
          rw [hmk2_off s₁ t₁ k ha hb, hmk2_off s₂ t₂ k ha hb]
        rw [ite_eq_left h1, ite_eq_left h2, hmk2_a, hmk2_b]
        have hfa : ∀ s t, (fun i : Fin 2 => mk2 s t (if i = 0 then a else b)) =
            (fun i => if i = 0 then s else t) := fun s t => funext fun i => by
          fin_cases i <;> simp [hmk2_a, hmk2_b]
        rw [hfa, hfa]
      · intro u hu
        have h1 : ¬(∀ k, k ≠ a → k ≠ b → y k = u k) := fun hc =>
          hu fun k ha hb => (hc k ha hb).symm.trans (hoff k ha hb)
        rw [hUab_apply, ite_eq_right h1, zero_mul]
    simp_rw [hinner]
    have hHmk : ∀ s₂ t₂ : Bool,
        Uab.valᴴ (mk2 s₂ t₂) x =
          (f a).valᴴ (fun _ => s₂) (fun _ => x a) * (f b).valᴴ (fun _ => t₂) (fun _ => x b) := by
      intro s₂ t₂
      rw [conjTranspose_apply, hUab_apply]
      have h1 : ∀ k, k ≠ a → k ≠ b → x k = mk2 s₂ t₂ k := fun k ha hb =>
        (hmk2_off s₂ t₂ k ha hb).symm
      rw [ite_eq_left h1, hmk2_a, hmk2_b, star_mul', conjTranspose_apply, conjTranspose_apply]
    simp_rw [hHmk, generalizedCnot_apply]
    have h1a := hunit a (y a) (x a)
    have h1b := hunit b (y b) (x b)
    have hpa := axisToZ_conj_pauliAxis (axis a) (y a) (x a)
    have hpb := axisToZ_conj_pauliAxis (axis b) (y b) (x b)
    have hsep : ∀ (P Q : Bool → Bool → ℂ),
        (∑ s₂ : Bool, ∑ t₂ : Bool,
          (∑ s₁ : Bool, ∑ t₁ : Bool,
            (f a).val (fun _ => y a) (fun _ => s₁) * (f b).val (fun _ => y b) (fun _ => t₁) *
            (P s₁ s₂ * Q t₁ t₂)) *
          ((f a).valᴴ (fun _ => s₂) (fun _ => x a) * (f b).valᴴ (fun _ => t₂) (fun _ => x b))) =
        (∑ s₁ : Bool, ∑ s₂ : Bool,
          (f a).val (fun _ => y a) (fun _ => s₁) * P s₁ s₂ *
            (f a).valᴴ (fun _ => s₂) (fun _ => x a)) *
        (∑ t₁ : Bool, ∑ t₂ : Bool,
          (f b).val (fun _ => y b) (fun _ => t₁) * Q t₁ t₂ *
            (f b).valᴴ (fun _ => t₂) (fun _ => x b)) := by
      intro P Q
      simp only [Fintype.sum_bool]
      ring
    have hlin : (∑ s₂ : Bool, ∑ t₂ : Bool,
        (∑ s₁ : Bool, ∑ t₁ : Bool,
          (f a).val (fun _ => y a) (fun _ => s₁) * (f b).val (fun _ => y b) (fun _ => t₁) *
          ((1 / 2 : ℂ) *
            ((if s₁ = s₂ then (1 : ℂ) else 0) * (if t₁ = t₂ then 1 else 0) +
             (axis a).matrix s₁ s₂ * (if t₁ = t₂ then 1 else 0) +
             (if s₁ = s₂ then 1 else 0) * (axis b).matrix t₁ t₂ -
             (axis a).matrix s₁ s₂ * (axis b).matrix t₁ t₂))) *
        ((f a).valᴴ (fun _ => s₂) (fun _ => x a) * (f b).valᴴ (fun _ => t₂) (fun _ => x b))) =
        (1 / 2 : ℂ) *
          ((if y a = x a then (1 : ℂ) else 0) * (if y b = x b then 1 else 0) +
           pauliZ (y a) (x a) * (if y b = x b then 1 else 0) +
           (if y a = x a then 1 else 0) * pauliZ (y b) (x b) -
           pauliZ (y a) (x a) * pauliZ (y b) (x b)) := by
      have hidA : (∑ s₁ : Bool, ∑ s₂ : Bool,
          (f a).val (fun _ => y a) (fun _ => s₁) * (if s₁ = s₂ then (1 : ℂ) else 0) *
            (f a).valᴴ (fun _ => s₂) (fun _ => x a)) =
          if y a = x a then 1 else 0 := by
        rw [← h1a]; refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single s₁]
        · simp [f]
        · intro s₂ _ hs; simp [Ne.symm hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hidB : (∑ t₁ : Bool, ∑ t₂ : Bool,
          (f b).val (fun _ => y b) (fun _ => t₁) * (if t₁ = t₂ then (1 : ℂ) else 0) *
            (f b).valᴴ (fun _ => t₂) (fun _ => x b)) =
          if y b = x b then 1 else 0 := by
        rw [← h1b]; refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Finset.sum_eq_single t₁]
        · simp [f]
        · intro t₂ _ ht; simp [Ne.symm ht]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hA1 := hsep (fun s₁ s₂ => if s₁ = s₂ then 1 else 0)
        (fun t₁ t₂ => if t₁ = t₂ then 1 else 0)
      have hA2 := hsep (axis a).matrix (fun t₁ t₂ => if t₁ = t₂ then 1 else 0)
      have hA3 := hsep (fun s₁ s₂ => if s₁ = s₂ then 1 else 0) (axis b).matrix
      have hA4 := hsep (axis a).matrix (axis b).matrix
      rw [hidA, hidB] at hA1
      rw [hpa, hidB] at hA2
      rw [hidA, hpb] at hA3
      rw [hpa, hpb] at hA4
      simp only [Fintype.sum_bool] at hA1 hA2 hA3 hA4 ⊢
      linear_combination (1 / 2 : ℂ) * (hA1 + hA2 + hA3 - hA4)
    simpa [PauliAxis.matrix_Z] using hlin
  · rw [ite_eq_right hoff]
    apply Finset.sum_eq_zero; intro v _
    rw [Matrix.mul_apply]
    by_cases hvx : ∀ k, k ≠ a → k ≠ b → v k = x k
    · have hzero : (∑ u : Fin n → Bool,
          Uab.val y u * (placeTwo (generalizedCnot (axis a) (axis b)) a b h).matrix.val u v) =
          0 := by
        apply Finset.sum_eq_zero; intro u _
        by_cases hyu : ∀ k, k ≠ a → k ≠ b → y k = u k
        · have huv : ¬(∀ k, k ≠ a → k ≠ b → u k = v k) := fun hc =>
            hoff fun k ha hb => (hyu k ha hb).trans ((hc k ha hb).trans (hvx k ha hb))
          rw [placeTwo_matrix_apply, ite_eq_right huv, mul_zero]
        · rw [hUab_apply, ite_eq_right hyu, zero_mul]
      rw [hzero, zero_mul]
    · rw [conjTranspose_apply, hUab_apply]
      have hxv : ¬(∀ k, k ≠ a → k ≠ b → x k = v k) := fun hc =>
        hvx fun k ha hb => (hc k ha hb).symm
      simp [hxv]

/-- Symmetry of `placeTwo (generalizedCnot p q) a b h` under swapping `(a, p)` and `(b, q)`. -/
private theorem placeTwo_generalizedCnot_swap {n : ℕ} (p q : PauliAxis) {a b : Fin n} (h : a ≠ b) :
    (placeTwo (generalizedCnot p q) a b h).matrix =
      (placeTwo (generalizedCnot q p) b a h.symm).matrix := by
  apply Subtype.ext; ext y x
  rw [placeTwo_matrix_apply, placeTwo_matrix_apply]
  have hiff : (∀ k, k ≠ a → k ≠ b → y k = x k) ↔ (∀ k, k ≠ b → k ≠ a → y k = x k) :=
    ⟨fun hc k hb ha => hc k ha hb, fun hc k ha hb => hc k hb ha⟩
  by_cases hoff : ∀ k, k ≠ a → k ≠ b → y k = x k
  · rw [ite_eq_left hoff, ite_eq_left (hiff.mp hoff), generalizedCnot_apply, generalizedCnot_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    ring
  · rw [ite_eq_right hoff, ite_eq_right (fun hc => hoff (hiff.mpr hc))]

/-- Explicit `Bool × Bool` matrix formula for `generalizedCnot p q`. -/
private noncomputable def genMat (p q : PauliAxis) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 2 : ℂ) •
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      p.matrix ⊗ₖ (1 : Matrix Bool Bool ℂ) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ q.matrix -
      p.matrix ⊗ₖ q.matrix)

/-- Two distinct generalized CNOTs on the SAME pair of qubits never commute. -/
private theorem genMat_not_commute_of_ne_left {p₁ p₂ q₁ q₂ : PauliAxis} (hp : p₁ ≠ p₂) :
    ¬Commute (genMat p₁ q₁) (genMat p₂ q₂) := by
  intro hcomm
  have h0 : Matrix.trace (((4 : ℂ) •
      (genMat p₁ q₁ * genMat p₂ q₂ - genMat p₂ q₂ * genMat p₁ q₁)) *
      ((p₁.matrix * p₂.matrix)ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) = 0 := by
    rw [hcomm.eq, sub_self, smul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hanti : p₁.matrix * p₂.matrix = -(p₂.matrix * p₁.matrix) := by
    cases p₁ <;> cases p₂ <;> first | exact absurd rfl hp |
      (ext a b; cases a <;> cases b <;>
        simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Y,
          PauliAxis.matrix_Z, pauliX_apply, pauliY_apply, pauliZ_apply])
  have hsq : ∀ p : PauliAxis, p.matrix * p.matrix = 1 := by
    intro p; cases p <;>
      (ext a b; cases a <;> cases b <;>
        simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Y,
          PauliAxis.matrix_Z, pauliX_apply, pauliY_apply, pauliZ_apply])
  have htr : ∀ p : PauliAxis, Matrix.trace p.matrix = 0 := by
    intro p; cases p <;>
      simp [Matrix.trace, Matrix.diag, PauliAxis.matrix_X, PauliAxis.matrix_Y,
        PauliAxis.matrix_Z, pauliX_apply, pauliY_apply, pauliZ_apply]
  have hkron_tr : ∀ (A B : Matrix Bool Bool ℂ),
      Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B := by
    intro A B
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    ring
  have htr_prod : Matrix.trace ((p₁.matrix * p₂.matrix) * (p₁.matrix * p₂.matrix)ᴴ) = 2 := by
    cases p₁ <;> cases p₂ <;> first | exact absurd rfl hp |
      (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        PauliAxis.matrix_X, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliX_apply, pauliY_apply,
        pauliZ_apply]; norm_num)
  have htr_id_prod : Matrix.trace ((p₁.matrix * p₂.matrix)ᴴ) = 0 := by
    cases p₁ <;> cases p₂ <;> first | exact absurd rfl hp |
      (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        PauliAxis.matrix_X, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliX_apply, pauliY_apply,
        pauliZ_apply])
  have htr_p1_prod : Matrix.trace (p₁.matrix * (p₁.matrix * p₂.matrix)ᴴ) = 0 := by
    cases p₁ <;> cases p₂ <;> first | exact absurd rfl hp |
      (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        PauliAxis.matrix_X, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliX_apply, pauliY_apply,
        pauliZ_apply])
  have htr_p2_prod : Matrix.trace (p₂.matrix * (p₁.matrix * p₂.matrix)ᴴ) = 0 := by
    cases p₁ <;> cases p₂ <;> first | exact absurd rfl hp |
      (simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        PauliAxis.matrix_X, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliX_apply, pauliY_apply,
        pauliZ_apply])
  have htr1 : Matrix.trace (1 : Matrix Bool Bool ℂ) = 2 := by
    simp [Matrix.trace, Matrix.diag]
  let P₁ := p₁.matrix; let P₂ := p₂.matrix; let Q₁ := q₁.matrix; let Q₂ := q₂.matrix
  have hcomm_exp : (4 : ℂ) • (genMat p₁ q₁ * genMat p₂ q₂ - genMat p₂ q₂ * genMat p₁ q₁) =
      (2 : ℂ) • ((P₁ * P₂) ⊗ₖ (1 : Matrix Bool Bool ℂ)) -
      (2 : ℂ) • ((P₁ * P₂) ⊗ₖ Q₂) -
      (2 : ℂ) • ((P₁ * P₂) ⊗ₖ Q₁) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ (Q₁ * Q₂ - Q₂ * Q₁) -
      P₂ ⊗ₖ (Q₁ * Q₂ - Q₂ * Q₁) -
      P₁ ⊗ₖ (Q₁ * Q₂ - Q₂ * Q₁) +
      (P₁ * P₂) ⊗ₖ (Q₁ * Q₂ + Q₂ * Q₁) := by
    have hP₂P₁ : P₂ * P₁ = -(P₁ * P₂) := by rw [hanti, neg_neg]
    have h4 : (4 : ℂ) * ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = 1 := by norm_num
    rw [genMat, genMat, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, ← smul_sub, smul_smul, h4, one_smul]
    simp only [add_mul, mul_add, sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
    change _ = _
    dsimp only [P₁, P₂, Q₁, Q₂] at hP₂P₁ ⊢
    rw [hP₂P₁]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, kroneckerMap_apply]
    ring
  rw [hcomm_exp] at h0
  dsimp only [P₁, P₂, Q₁, Q₂] at h0
  simp only [add_mul, sub_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hkron_tr,
    htr_prod, htr_id_prod, htr_p1_prod, htr_p2_prod, htr1, htr, mul_zero, zero_mul, smul_eq_mul,
    sub_zero, add_zero] at h0
  by_cases hq : q₁ = q₂
  · subst hq
    have hQsq : q₁.matrix * q₁.matrix = 1 := hsq q₁
    rw [hQsq, htr1] at h0
    norm_num at h0
  · have hQanti : q₁.matrix * q₂.matrix + q₂.matrix * q₁.matrix = 0 := by
      cases q₁ <;> cases q₂ <;> first | exact absurd rfl hq |
        (ext a b; cases a <;> cases b <;>
          simp [Matrix.add_apply, Matrix.mul_apply, PauliAxis.matrix_X,
            PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliX_apply, pauliY_apply,
            pauliZ_apply])
    rw [← Matrix.trace_add, hQanti, Matrix.trace_zero] at h0
    norm_num at h0

/-- Negative-eigenvalue (`-1`) eigenvector of `q.matrix` for each Pauli axis `q`. -/
private def pauliNegVec : PauliAxis → Bool → ℂ
  | .Z, false => 0
  | .Z, true => 1
  | .X, false => 1
  | .X, true => -1
  | .Y, false => 1
  | .Y, true => -Complex.I

private theorem pauliNegVec_true_ne_zero (q : PauliAxis) : pauliNegVec q true ≠ 0 := by
  cases q <;> simp [pauliNegVec]

private theorem pauliAxis_mulVec_negVec (q : PauliAxis) (b : Bool) :
    ∑ x : Bool, q.matrix b x * pauliNegVec q x = -pauliNegVec q b := by
  cases q <;> cases b <;>
    simp [pauliNegVec, PauliAxis.matrix_X, PauliAxis.matrix_Y,
      PauliAxis.matrix_Z, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Two commuting generalized CNOT gates agree on the Pauli axis of every shared qubit. -/
private theorem placeTwo_generalizedCnot_commute_same_first {n : ℕ}
    {p₁ q₁ p₂ q₂ : PauliAxis} {a b₁ b₂ : Fin n} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂)
    (hcomm : Commute (placeTwo (generalizedCnot p₁ q₁) a b₁ h₁).matrix
      (placeTwo (generalizedCnot p₂ q₂) a b₂ h₂).matrix) :
    p₁ = p₂ := by
  by_contra hp
  by_cases hb : b₁ = b₂
  · subst hb
    apply genMat_not_commute_of_ne_left (q₁ := q₁) (q₂ := q₂) hp
    rw [Commute, SemiconjBy]
    ext ⟨y₀, y₁⟩ ⟨x₀, x₁⟩
    let mk2 : Bool → Bool → (Fin n → Bool) := fun s t =>
      Function.update (Function.update (fun _ => false) a s) b₁ t
    have hmk_a : ∀ s t, mk2 s t a = s := fun s t => by simp [mk2, Function.update_of_ne h₁]
    have hmk_b : ∀ s t, mk2 s t b₁ = t := fun s t => by simp [mk2]
    have hmk_off : ∀ s t k, k ≠ a → k ≠ b₁ → mk2 s t k = false := fun s t k ha hb => by
      simp [mk2, Function.update_of_ne hb, Function.update_of_ne ha]
    have heq := congrFun (congrFun (congrArg Subtype.val hcomm.eq) (mk2 y₀ y₁)) (mk2 x₀ x₁)
    have hprod_eq : ∀ (g₁ g₂ : PauliAxis × PauliAxis),
        ((placeTwo (generalizedCnot g₁.1 g₁.2) a b₁ h₁).matrix.val *
          (placeTwo (generalizedCnot g₂.1 g₂.2) a b₁ h₁).matrix.val)
          (mk2 y₀ y₁) (mk2 x₀ x₁) =
        (genMat g₁.1 g₁.2 * genMat g₂.1 g₂.2) (y₀, y₁) (x₀, x₁) := by
      intro g₁ g₂
      rw [Matrix.mul_apply, Matrix.mul_apply]
      let S : Finset (Fin n → Bool) :=
        Finset.univ.filter fun w => ∀ k, k ≠ a → k ≠ b₁ → w k = false
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · let e2 : Bool × Bool ≃ S :=
          { toFun := fun p => ⟨mk2 p.1 p.2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_off p.1 p.2⟩⟩
            invFun := fun w => (w.1 a, w.1 b₁)
            left_inv := fun ⟨s, t⟩ => Prod.ext (hmk_a s t) (hmk_b s t)
            right_inv := fun ⟨w, hw⟩ => Subtype.ext (by
              funext k; dsimp only; by_cases hkb : k = b₁
              · subst hkb; exact hmk_b _ _
              · by_cases hka : k = a
                · subst hka; exact hmk_a _ _
                · rw [hmk_off _ _ k hka hkb]
                  exact ((Finset.mem_filter.mp hw).2 k hka hkb).symm) }
        rw [← Finset.sum_coe_sort S _, ← Equiv.sum_comp e2]
        refine Finset.sum_congr rfl fun ⟨s, t⟩ _ => ?_
        dsimp only [e2, Equiv.coe_fn_mk]
        rw [placeTwo_matrix_apply, placeTwo_matrix_apply]
        have hc1 : ∀ k, k ≠ a → k ≠ b₁ → mk2 y₀ y₁ k = mk2 s t k := fun k ha hb => by
          rw [hmk_off _ _ k ha hb, hmk_off _ _ k ha hb]
        have hc2 : ∀ k, k ≠ a → k ≠ b₁ → mk2 s t k = mk2 x₀ x₁ k := fun k ha hb => by
          rw [hmk_off _ _ k ha hb, hmk_off _ _ k ha hb]
        rw [ite_eq_left hc1, ite_eq_left hc2]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [generalizedCnot_apply, genMat, Matrix.smul_apply, Matrix.add_apply,
          Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul, h10, ↓reduceIte,
          hmk_a, hmk_b]
      · intro w _ hw
        have hw' : ¬(∀ k, k ≠ a → k ≠ b₁ → mk2 y₀ y₁ k = w k) := by
          intro hc; apply hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ha hb => ?_⟩
          rw [← hc k ha hb, hmk_off _ _ k ha hb]
        rw [placeTwo_matrix_apply, ite_eq_right hw', zero_mul]
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hprod_eq (p₁, q₁) (p₂, q₂),
      hprod_eq (p₂, q₂) (p₁, q₁)] at heq
    exact heq
  · have hact_g : ∀ (p q : PauliAxis) (b : Fin n) (hab : a ≠ b) (v : Fin n → Bool → ℂ),
        (∀ y : Bool, ∑ x : Bool, q.matrix y x * v b x = -v b y) →
        ∀ (w : Fin n → Bool),
          ((placeTwo (generalizedCnot p q) a b hab).matrix.val *ᵥ
            (fun x : Fin n → Bool => ∏ k : Fin n, v k (x k))) w =
          (∑ x₀ : Bool, p.matrix (w a) x₀ * v a x₀) *
            ∏ k ∈ Finset.univ.erase a, v k (w k) := by
      intro p q b hab v hv w
      rw [Matrix.mulVec, dotProduct]
      let mk2 : Bool → Bool → (Fin n → Bool) := fun s t =>
        Function.update (Function.update w a s) b t
      have hmk_a : ∀ s t, mk2 s t a = s := fun s t => by simp [mk2, Function.update_of_ne hab]
      have hmk_b : ∀ s t, mk2 s t b = t := fun s t => by simp [mk2]
      have hmk_off : ∀ s t k, k ≠ a → k ≠ b → mk2 s t k = w k := fun s t k ha hb' => by
        simp [mk2, Function.update_of_ne hb', Function.update_of_ne ha]
      let S : Finset (Fin n → Bool) :=
        Finset.univ.filter fun x => ∀ k, k ≠ a → k ≠ b → w k = x k
      let F : (Fin n → Bool) → ℂ := fun x =>
        (placeTwo (generalizedCnot p q) a b hab).matrix.val w x * ∏ k : Fin n, v k (x k)
      change ∑ x : Fin n → Bool, F x = _
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · let e2 : Bool × Bool ≃ S :=
          { toFun := fun r => ⟨mk2 r.1 r.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun k ha hb' => (hmk_off r.1 r.2 k ha hb').symm⟩⟩
            invFun := fun x => (x.1 a, x.1 b)
            left_inv := fun ⟨s, t⟩ => Prod.ext (hmk_a s t) (hmk_b s t)
            right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
              funext k; dsimp only; by_cases hkb : k = b
              · subst hkb; exact hmk_b _ _
              · by_cases hka : k = a
                · subst hka; exact hmk_a _ _
                · rw [hmk_off _ _ k hka hkb]; exact (Finset.mem_filter.mp hx).2 k hka hkb) }
        rw [← Finset.sum_coe_sort S F, ← Equiv.sum_comp e2, Fintype.sum_prod_type]
        have hprod_ab : ∀ s t : Bool,
            (∏ k : Fin n, v k (mk2 s t k)) =
              v a s * v b t * ∏ k ∈ (Finset.univ.erase a).erase b, v k (w k) := by
          intro s t
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase (Finset.univ.erase a) _
              (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            ← mul_assoc, hmk_a, hmk_b]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
          have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hmk_off s t k hka hkb]
        have hterm : ∀ s t : Bool,
            F (mk2 s t) =
            (1 / 2 : ℂ) *
              ((if w a = s then 1 else 0) * (if w b = t then 1 else 0) +
               p.matrix (w a) s * (if w b = t then 1 else 0) +
               (if w a = s then 1 else 0) * q.matrix (w b) t -
               p.matrix (w a) s * q.matrix (w b) t) *
              (v a s * v b t * ∏ k ∈ (Finset.univ.erase a).erase b, v k (w k)) := by
          intro s t
          dsimp only [F]
          rw [placeTwo_matrix_apply, ite_eq_left (fun k ha hb' => (hmk_off s t k ha hb').symm),
            generalizedCnot_apply, hprod_ab]
          simp [hmk_a, hmk_b]
        change ∑ s : Bool, ∑ t : Bool, F (mk2 s t) = _
        simp_rw [hterm]
        have hvb := hv (w b)
        rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun k => v k (w k))
          (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
        simp only [Fintype.sum_bool] at hvb ⊢
        set R := ∏ k ∈ (Finset.univ.erase a).erase b, v k (w k)
        cases hwa : w a <;> cases hwb : w b <;> simp [hwb] at hvb ⊢
        · linear_combination (1 / 2 : ℂ) *
            ((1 - p.matrix false false) * v a false - p.matrix false true * v a true) * R * hvb
        · linear_combination (1 / 2 : ℂ) *
            ((1 - p.matrix false false) * v a false - p.matrix false true * v a true) * R * hvb
        · linear_combination (1 / 2 : ℂ) *
            ((1 - p.matrix true true) * v a true - p.matrix true false * v a false) * R * hvb
        · linear_combination (1 / 2 : ℂ) *
            ((1 - p.matrix true true) * v a true - p.matrix true false * v a false) * R * hvb
      · intro x _ hx
        dsimp only [F]
        rw [placeTwo_matrix_apply, ite_eq_right (by simpa [S] using hx), zero_mul]
    have hne_mat : ∃ (y₀ x₀ : Bool),
        (p₁.matrix * p₂.matrix) y₀ x₀ ≠ (p₂.matrix * p₁.matrix) y₀ x₀ := by
      cases p₁ <;> cases p₂
      · exact absurd rfl hp
      · exact ⟨false, false, by
          simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Y, pauliX_apply,
            pauliY_apply, Complex.ext_iff]; norm_num⟩
      · exact ⟨false, true, by
          simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Z, pauliX_apply,
            pauliZ_apply, Complex.ext_iff]; norm_num⟩
      · exact ⟨false, false, by
          simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Y, pauliX_apply,
            pauliY_apply, Complex.ext_iff]; norm_num⟩
      · exact absurd rfl hp
      · exact ⟨false, true, by
          simp [Matrix.mul_apply, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliY_apply,
            pauliZ_apply, Complex.ext_iff]; norm_num⟩
      · exact ⟨false, true, by
          simp [Matrix.mul_apply, PauliAxis.matrix_X, PauliAxis.matrix_Z, pauliX_apply,
            pauliZ_apply, Complex.ext_iff]; norm_num⟩
      · exact ⟨false, true, by
          simp [Matrix.mul_apply, PauliAxis.matrix_Y, PauliAxis.matrix_Z, pauliY_apply,
            pauliZ_apply, Complex.ext_iff]; norm_num⟩
      · exact absurd rfl hp
    rcases hne_mat with ⟨y₀, x₀, hne_entry⟩
    let v : Fin n → Bool → ℂ := fun k t =>
      if k = a then (if t = x₀ then 1 else 0)
      else if k = b₁ then pauliNegVec q₁ t
      else if k = b₂ then pauliNegVec q₂ t
      else if t = false then 1 else 0
    let w : Fin n → Bool := fun k =>
      if k = a then y₀ else if k = b₁ then true else if k = b₂ then true else false
    have hmul_eq := congrFun
      (congrArg (fun M : Matrix _ _ ℂ => M *ᵥ fun x => ∏ k : Fin n, v k (x k))
        (congrArg Subtype.val hcomm.eq)) w
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at hmul_eq
    have hv1 : ∀ y : Bool, ∑ x : Bool, q₁.matrix y x * v b₁ x = -v b₁ y := fun y => by
      simpa [v, h₁.symm] using pauliAxis_mulVec_negVec q₁ y
    have hv2 : ∀ y : Bool, ∑ x : Bool, q₂.matrix y x * v b₂ x = -v b₂ y := fun y => by
      simpa [v, h₂.symm, Ne.symm hb] using pauliAxis_mulVec_negVec q₂ y
    have hlhs1 : (placeTwo (generalizedCnot p₂ q₂) a b₂ h₂).matrix.val *ᵥ
        (fun x => ∏ k : Fin n, v k (x k)) =
        fun x =>
          ∏ k : Fin n, (Function.update v a (fun t => ∑ s, p₂.matrix t s * v a s)) k (x k) := by
      funext x
      rw [hact_g p₂ q₂ b₂ h₂ v hv2 x, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    have hrhs1 : (placeTwo (generalizedCnot p₁ q₁) a b₁ h₁).matrix.val *ᵥ
        (fun x => ∏ k : Fin n, v k (x k)) =
        fun x =>
          ∏ k : Fin n, (Function.update v a (fun t => ∑ s, p₁.matrix t s * v a s)) k (x k) := by
      funext x
      rw [hact_g p₁ q₁ b₁ h₁ v hv1 x, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [Function.update_self]
      congr 1; refine Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hlhs1, hrhs1] at hmul_eq
    have hv1' : ∀ y : Bool,
        ∑ x : Bool, q₁.matrix y x *
          (Function.update v a (fun t => ∑ s, p₂.matrix t s * v a s)) b₁ x =
        -(Function.update v a (fun t => ∑ s, p₂.matrix t s * v a s)) b₁ y :=
      fun y => by simpa [Function.update_of_ne h₁.symm] using hv1 y
    have hv2' : ∀ y : Bool,
        ∑ x : Bool, q₂.matrix y x *
          (Function.update v a (fun t => ∑ s, p₁.matrix t s * v a s)) b₂ x =
        -(Function.update v a (fun t => ∑ s, p₁.matrix t s * v a s)) b₂ y :=
      fun y => by simpa [Function.update_of_ne h₂.symm] using hv2 y
    rw [hact_g p₁ q₁ b₁ h₁ _ hv1' w, hact_g p₂ q₂ b₂ h₂ _ hv2' w] at hmul_eq
    have hprod_ne : (∏ k ∈ Finset.univ.erase a,
        (Function.update v a (fun t => ∑ s, p₂.matrix t s * v a s)) k (w k)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      have hka : k ≠ a := (Finset.mem_erase.mp hk).1
      rw [Function.update_of_ne hka]
      dsimp only [v, w]
      by_cases hkb1 : k = b₁
      · subst hkb1; simp [hka, pauliNegVec_true_ne_zero]
      · by_cases hkb2 : k = b₂
        · subst hkb2; simp [hka, hkb1, pauliNegVec_true_ne_zero]
        · simp [hka, hkb1, hkb2]
    have hprod_eq' : (∏ k ∈ Finset.univ.erase a,
        (Function.update v a (fun t => ∑ s, p₂.matrix t s * v a s)) k (w k)) =
        (∏ k ∈ Finset.univ.erase a,
        (Function.update v a (fun t => ∑ s, p₁.matrix t s * v a s)) k (w k)) :=
      Finset.prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,
          Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [← hprod_eq'] at hmul_eq
    have hscal := mul_right_cancel₀ hprod_ne hmul_eq
    simp only [Function.update_self, w, ↓reduceIte, v] at hscal
    have hL : (∑ x : Bool, p₁.matrix y₀ x * ∑ s : Bool, p₂.matrix x s * if s = x₀ then 1 else 0) =
        (p₁.matrix * p₂.matrix) y₀ x₀ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hR : (∑ x : Bool, p₂.matrix y₀ x * ∑ s : Bool, p₁.matrix x s * if s = x₀ then 1 else 0) =
        (p₂.matrix * p₁.matrix) y₀ x₀ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hL, hR] at hscal
    exact hne_entry hscal

/-! ### Part 3: Canonical layer decomposition and telescoping into `𝒮 - CZ - 𝒮 - ... - 𝒮` -/

/-- Every commuting layer over `generalizedCliffordGateSet` decomposes as
`U_axis⁻¹ * czEdgeMat E * (U_axis * singleQubitLayer f)` with `E.card ≤ two-qubit gate count`. -/
theorem generalizedCliffordLayer_decomp {n : ℕ} {L : Circuit n}
    (hL : IsCommutingLayer generalizedCliffordGateSet L) :
    ∃ (axis : Fin n → PauliAxis) (f : Fin n → Gate 1)
      (E : Finset {p : Fin n × Fin n // p.1 < p.2}),
      (∀ q, f q ∈ singleQubitCliffordGroup) ∧
      E.card ≤ (L.filter fun g => decide (g.arity = 2)).length ∧
      L.matrix =
        (singleQubitLayer fun q => (axisToZ (axis q))⁻¹).matrix *
        czEdgeMat E *
        (singleQubitLayer fun q => axisToZ (axis q) * f q).matrix := by
  classical
  let L₁ : Circuit n := L.filter fun g => decide (g.arity = 1)
  let L₂ : Circuit n := L.filter fun g => decide (g.arity = 2)
  have harity : ∀ g ∈ L, g.arity = 1 ∨ g.arity = 2 := by
    intro g hg
    rcases (mem_generalizedCliffordGateSet_iff _).mp (hL.isOver g hg) with
      ⟨a, b, h2⟩ | ⟨U, _, h1⟩
    · right; exact congrArg Sigma.fst h2
    · left; exact congrArg Sigma.fst h1
  have h12 : decide (1 = 2) = false := rfl
  have h21 : decide (2 = 1) = false := rfl
  have hsplit : ∀ (M : Circuit n),
      (∀ g ∈ M, g ∈ L) →
      M.matrix = Circuit.matrix (M.filter fun g => decide (g.arity = 2)) *
        Circuit.matrix (M.filter fun g => decide (g.arity = 1)) := by
    intro M hsub
    induction M with
    | nil => simp
    | cons g gs ih =>
      have hgL : g ∈ L := hsub g List.mem_cons_self
      have hgsL : ∀ g' ∈ gs, g' ∈ L := fun g' h => hsub g' (List.mem_cons_of_mem g h)
      have ih' := ih hgsL
      have hcomm_L1 : Commute (Circuit.matrix (gs.filter fun g' => decide (g'.arity = 1)))
          g.matrix := by
        have haux : ∀ K : Circuit n, (∀ g' ∈ K, g' ∈ L) → Commute K.matrix g.matrix := by
          intro K hK; induction K with
          | nil => simp [Commute.one_left]
          | cons k ks ihk =>
            simp only [Circuit.matrix_cons]
            exact (ihk fun g' h => hK g' (List.mem_cons_of_mem k h)).mul_left
              (hL.commute _ (hK k List.mem_cons_self) _ hgL)
        exact haux _ (fun g' h => hgsL g' (List.mem_filter.mp h).1)
      rcases harity g hgL with h1 | h2
      · simp only [List.filter_cons, h1, decide_true, h12, Bool.false_eq_true, ↓reduceIte,
          Circuit.matrix_cons, ih', mul_assoc]
      · simp only [List.filter_cons, h2, decide_true, h21, Bool.false_eq_true, ↓reduceIte,
          Circuit.matrix_cons, ih']
        calc Circuit.matrix (gs.filter fun g' => decide (g'.arity = 2)) *
              Circuit.matrix (gs.filter fun g' => decide (g'.arity = 1)) * g.matrix
            = Circuit.matrix (gs.filter fun g' => decide (g'.arity = 2)) *
                (Circuit.matrix (gs.filter fun g' => decide (g'.arity = 1)) * g.matrix) := by
              simp only [mul_assoc]
          _ = Circuit.matrix (gs.filter fun g' => decide (g'.arity = 2)) *
                (g.matrix * Circuit.matrix (gs.filter fun g' => decide (g'.arity = 1))) := by
              rw [hcomm_L1.eq]
          _ = _ := by simp only [mul_assoc]
  have hL_mat : L.matrix = L₂.matrix * L₁.matrix := hsplit L (fun _ h => h)
  have hL1 : ∃ f : Fin n → Gate 1,
      (∀ q, f q ∈ singleQubitCliffordGroup) ∧ L₁.matrix = (singleQubitLayer f).matrix := by
    have haux : ∀ K : Circuit n, (∀ g ∈ K, g ∈ L ∧ g.arity = 1) →
        ∃ f : Fin n → Gate 1,
          (∀ q, f q ∈ singleQubitCliffordGroup) ∧ K.matrix = (singleQubitLayer f).matrix := by
      intro K hK
      induction K with
      | nil => exact ⟨fun _ => 1, fun _ => one_mem _, by rw [singleQubitLayer_one]; simp⟩
      | cons g gs ih =>
        rcases ih (fun g' h => hK g' (List.mem_cons_of_mem g h)) with ⟨f, hf, hmat⟩
        have hg := hK g List.mem_cons_self
        rcases (mem_generalizedCliffordGateSet_iff _).mp (hL.isOver g hg.1) with
          ⟨_, _, h2⟩ | ⟨U, hU, h1⟩
        · have hfst := congrArg Sigma.fst h2; simp only at hfst; omega
        · cases g with
          | mk arity gate wires =>
            simp only [Sigma.mk.inj_iff] at h1
            rcases h1 with ⟨rfl, hgate_eq⟩
            have hgate_mem : gate ∈ singleQubitCliffordGroup := (eq_of_heq hgate_eq) ▸ hU
            have hplace : (PlacedGate.mk 1 gate wires).matrix =
                (singleQubitLayer fun r => if r = wires 0 then gate else 1).matrix := by
              rw [placedGate1_matrix_eq_placeOne]
              have haux2 : ∀ M : List (Fin n), M.Nodup →
                  Circuit.matrix (M.map fun r => placeOne (if r = wires 0 then gate else 1) r) =
                    if wires 0 ∈ M then (placeOne gate (wires 0)).matrix else 1 := by
                intro M hM; induction M with
                | nil => simp
                | cons r rs ihr =>
                  rcases List.nodup_cons.mp hM with ⟨hr, hrs⟩
                  simp only [List.map_cons, Circuit.matrix_cons, ihr hrs, List.mem_cons]
                  by_cases hrw : r = wires 0
                  · subst hrw; simp [hr]
                  · have hne : wires 0 ≠ r := Ne.symm hrw
                    simp [hrw, hne, placeOne_matrix_one]
              rw [singleQubitLayer_eq]
              simpa using (haux2 (List.finRange n) (List.nodup_finRange n)).symm
            refine ⟨fun r => f r * (if r = wires 0 then gate else 1), fun r => ?_, ?_⟩
            · refine mul_mem (hf r) ?_
              by_cases hr : r = wires 0
              · simp [hr, hgate_mem]
              · simp [hr]
            · rw [Circuit.matrix_cons, hmat, hplace, singleQubitLayer_matrix_mul]
    exact haux L₁ (fun g hg => by
      have hm := List.mem_filter.mp hg
      exact ⟨hm.1, of_decide_eq_true hm.2⟩)
  rcases hL1 with ⟨f, hf, hL1_mat⟩
  have h2gate : ∀ g ∈ L₂, ∃ (p q : PauliAxis) (a b : Fin n) (h : a ≠ b),
      g.matrix = (placeTwo (generalizedCnot p q) a b h).matrix := by
    intro g hg
    have hm := List.mem_filter.mp hg
    have har : g.arity = 2 := of_decide_eq_true hm.2
    rcases (mem_generalizedCliffordGateSet_iff _).mp (hL.isOver g hm.1) with
      ⟨p, q, h2⟩ | ⟨_, _, h1⟩
    · cases g with
      | mk arity gate wires =>
        simp only [Sigma.mk.inj_iff] at h2
        rcases h2 with ⟨rfl, hgate_eq⟩
        have hgate' : gate = generalizedCnot p q := eq_of_heq hgate_eq
        subst hgate'
        have hne : wires 0 ≠ wires 1 := fun h => by have := wires.injective h; simp at this
        exact ⟨p, q, wires 0, wires 1, hne, placedGate2_matrix_eq_placeTwo _ wires⟩
    · have hfst := congrArg Sigma.fst h1; simp only at hfst; omega
  let touches (k : Fin n) (p : PauliAxis) : Prop :=
    ∃ g ∈ L₂, ∃ (q : PauliAxis) (b : Fin n) (h : k ≠ b),
      g.matrix = (placeTwo (generalizedCnot p q) k b h).matrix
  let axis : Fin n → PauliAxis := fun k =>
    if h : ∃ p, touches k p then Classical.choose h else .Z
  have haxis_agree : ∀ (g : PlacedGate n), g ∈ L₂ →
      ∀ (p q : PauliAxis) (a b : Fin n) (h : a ≠ b),
      g.matrix = (placeTwo (generalizedCnot p q) a b h).matrix →
      axis a = p ∧ axis b = q := by
    intro g hg p q a b h hgmat
    have htouch_a : touches a p := ⟨g, hg, q, b, h, hgmat⟩
    have htouch_b : touches b q :=
      ⟨g, hg, p, a, h.symm, hgmat.trans (placeTwo_generalizedCnot_swap p q h)⟩
    have huniq : ∀ k p₁ p₂, touches k p₁ → touches k p₂ → p₁ = p₂ := by
      rintro k p₁ p₂ ⟨g₁, hg₁, q₁, b₁, h₁, hm₁⟩ ⟨g₂, hg₂, q₂, b₂, h₂, hm₂⟩
      have hcomm := hL.commute _ (List.mem_filter.mp hg₁).1 _ (List.mem_filter.mp hg₂).1
      rw [hm₁, hm₂] at hcomm
      exact placeTwo_generalizedCnot_commute_same_first h₁ h₂ hcomm
    constructor
    · have hex : ∃ p', touches a p' := ⟨p, htouch_a⟩
      simpa [axis, hex] using
        huniq a (Classical.choose hex) p (Classical.choose_spec hex) htouch_a
    · have hex : ∃ q', touches b q' := ⟨q, htouch_b⟩
      simpa [axis, hex] using
        huniq b (Classical.choose hex) q (Classical.choose_spec hex) htouch_b
  let Uaxis := (singleQubitLayer fun q => axisToZ (axis q)).matrix
  have hUaxis_inv : Uaxis⁻¹ = (singleQubitLayer fun q => (axisToZ (axis q))⁻¹).matrix := by
    apply inv_eq_of_mul_eq_one_right
    rw [singleQubitLayer_matrix_mul]
    simpa using singleQubitLayer_one n
  have hL2_conj : ∀ K : Circuit n, (∀ g ∈ K, g ∈ L₂) →
      ∃ E : Finset {p : Fin n × Fin n // p.1 < p.2},
        E.card ≤ K.length ∧ Uaxis * K.matrix * Uaxis⁻¹ = czEdgeMat E := by
    intro K hK
    induction K with
    | nil =>
      refine ⟨∅, by simp, ?_⟩
      rw [Circuit.matrix_nil, mul_one, mul_inv_cancel, czEdgeMat_empty]
    | cons g gs ih =>
      rcases ih (fun g' h => hK g' (List.mem_cons_of_mem g h)) with ⟨E, hEcard, hEeq⟩
      have hg2 := hK g List.mem_cons_self
      rcases h2gate g hg2 with ⟨p, q, a, b, hab, hgmat⟩
      rcases haxis_agree g hg2 p q a b hab hgmat with ⟨ha_ax, hb_ax⟩
      subst ha_ax; subst hb_ax
      have hconj_g : Uaxis * g.matrix * Uaxis⁻¹ = (czPlaced a b hab).matrix := by
        apply Subtype.ext
        rw [hgmat, Submonoid.coe_mul, Submonoid.coe_mul]
        have hUinv_val : Uaxis⁻¹.val = Uaxis.valᴴ := star_eq_conjTranspose Uaxis.val
        rw [hUinv_val]
        exact singleQubitLayer_conj_generalizedCnot axis hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · let e : {p : Fin n × Fin n // p.1 < p.2} := ⟨(a, b), hlt⟩
        refine ⟨symmDiff E {e}, ?_, ?_⟩
        · have hsd : (symmDiff E {e}).card ≤ E.card + 1 := by
            by_cases he : e ∈ E
            · have : symmDiff E {e} = E.erase e := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
                by_cases hxe : x = e <;> simp [hxe, he]
              rw [this]; exact le_trans (Finset.card_erase_le) (Nat.le_succ _)
            · have : symmDiff E {e} = insert e E := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hxe : x = e <;> simp [hxe, he]
              rw [this, Finset.card_insert_of_notMem he]
          simpa using le_trans hsd (Nat.add_le_add_right hEcard 1)
        · rw [Circuit.matrix_cons]
          calc Uaxis * (Circuit.matrix gs * g.matrix) * Uaxis⁻¹
              = (Uaxis * Circuit.matrix gs * Uaxis⁻¹) * (Uaxis * g.matrix * Uaxis⁻¹) := by
                simp only [mul_assoc, inv_mul_cancel_left]
            _ = czEdgeMat E * (czPlaced a b hab).matrix := by rw [hEeq, hconj_g]
            _ = czEdgeMat (symmDiff E {e}) := czEdgeMat_symmDiff_singleton E e
      · let e : {p : Fin n × Fin n // p.1 < p.2} := ⟨(b, a), hgt⟩
        have hcz_swap : (czPlaced a b hab).matrix = (czPlaced b a hab.symm).matrix := by
          apply Subtype.ext; ext y x
          rw [czPlaced_matrix_apply, czPlaced_matrix_apply, Bool.and_comm]
        refine ⟨symmDiff E {e}, ?_, ?_⟩
        · have hsd : (symmDiff E {e}).card ≤ E.card + 1 := by
            by_cases he : e ∈ E
            · have : symmDiff E {e} = E.erase e := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
                by_cases hxe : x = e <;> simp [hxe, he]
              rw [this]; exact le_trans (Finset.card_erase_le) (Nat.le_succ _)
            · have : symmDiff E {e} = insert e E := by
                ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
                by_cases hxe : x = e <;> simp [hxe, he]
              rw [this, Finset.card_insert_of_notMem he]
          simpa using le_trans hsd (Nat.add_le_add_right hEcard 1)
        · rw [Circuit.matrix_cons]
          calc Uaxis * (Circuit.matrix gs * g.matrix) * Uaxis⁻¹
              = (Uaxis * Circuit.matrix gs * Uaxis⁻¹) * (Uaxis * g.matrix * Uaxis⁻¹) := by
                simp only [mul_assoc, inv_mul_cancel_left]
            _ = czEdgeMat E * (czPlaced b a hab.symm).matrix := by rw [hEeq, hconj_g, hcz_swap]
            _ = czEdgeMat (symmDiff E {e}) := czEdgeMat_symmDiff_singleton E e
  rcases hL2_conj L₂ (fun _ h => h) with ⟨E, hEcard, hEeq⟩
  refine ⟨axis, f, E, hf, hEcard, ?_⟩
  have hL2_eq : L₂.matrix = Uaxis⁻¹ * czEdgeMat E * Uaxis := by
    rw [← hEeq]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  rw [hL_mat, hL2_eq, hL1_mat, hUaxis_inv]
  simp only [Uaxis, mul_assoc, singleQubitLayer_matrix_mul]

/-- Telescoping a `d`-layer circuit (`d ≥ 1`) over `generalizedCliffordGateSet` into `d` arbitrary
single-qubit Clifford layers, `d` CZ edge-set layers of total size `≤ C.twoQubitSize`, and one
final basis-change layer of `3^n` choices. -/
theorem generalizedCliffordCircuit_telescope {n : ℕ}
    (C : LayeredCircuit generalizedCliffordGateSet n) (hd : 1 ≤ C.depth) :
    ∃ (S : Fin C.depth → Fin n → Gate 1) (finalAxis : Fin n → PauliAxis)
      (E : Fin C.depth → Finset {p : Fin n × Fin n // p.1 < p.2}),
      (∀ r q, S r q ∈ singleQubitCliffordGroup) ∧
      (∑ r : Fin C.depth, (E r).card) ≤ C.twoQubitSize ∧
      C.matrix =
        (singleQubitLayer fun q => (axisToZ (finalAxis q))⁻¹).matrix *
        (List.ofFn fun r : Fin C.depth =>
          czEdgeMat (E r) * (singleQubitLayer (S r)).matrix).reverse.prod := by
  have hlen : C.depth = C.layers.length := LayeredCircuit.depth_eq_layers_length C
  have hlayer : ∀ r : Fin C.depth,
      ∃ (axis : Fin n → PauliAxis) (f : Fin n → Gate 1)
        (E : Finset {p : Fin n × Fin n // p.1 < p.2}),
        (∀ q, f q ∈ singleQubitCliffordGroup) ∧
        E.card ≤ ((C.layers[r.val]'(hlen ▸ r.isLt)).filter fun g => decide (g.arity = 2)).length ∧
        (C.layers[r.val]'(hlen ▸ r.isLt)).matrix =
          (singleQubitLayer fun q => (axisToZ (axis q))⁻¹).matrix *
          czEdgeMat E *
          (singleQubitLayer fun q => axisToZ (axis q) * f q).matrix := fun r =>
    generalizedCliffordLayer_decomp (C.isCommuting _ (List.getElem_mem (hlen ▸ r.isLt)))
  choose axis f E hf hEcard hLmat using hlayer
  let S : Fin C.depth → Fin n → Gate 1 := fun r q =>
    if hr : r.val = 0 then axisToZ (axis r q) * f r q
    else axisToZ (axis r q) * f r q * (axisToZ (axis ⟨r.val - 1, by omega⟩ q))⁻¹
  have hSmem : ∀ r q, S r q ∈ singleQubitCliffordGroup := by
    intro r q; dsimp only [S]
    by_cases hr : r.val = 0
    · simp only [hr, ↓reduceDIte]
      exact mul_mem (axisToZ_mem_singleQubitCliffordGroup _) (hf r q)
    · simp only [hr, ↓reduceDIte]
      exact mul_mem (mul_mem (axisToZ_mem_singleQubitCliffordGroup _) (hf r q))
        (inv_mem (axisToZ_mem_singleQubitCliffordGroup _))
  have htwoQ : ∑ r : Fin C.depth, (E r).card ≤ C.twoQubitSize := by
    rw [LayeredCircuit.twoQubitSize_eq_layers_sum]
    have hsum_list :
        (C.layers.map fun L => (L.filter fun g => decide (g.arity = 2)).length).sum =
        ∑ r : Fin C.depth,
          ((C.layers[r.val]'(hlen ▸ r.isLt)).filter fun g => decide (g.arity = 2)).length := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro k h1 h2
      simp
    rw [hsum_list]
    exact Finset.sum_le_sum fun r _ => hEcard r
  refine ⟨S, axis ⟨C.depth - 1, by omega⟩, E, hSmem, htwoQ, ?_⟩
  have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ C.depth),
      Circuit.matrix (C.layers.take k).flatten =
        (singleQubitLayer fun q => (axisToZ (axis ⟨k - 1, by omega⟩ q))⁻¹).matrix *
        ((List.ofFn fun r : Fin k =>
          czEdgeMat (E ⟨r.val, by omega⟩) *
            (singleQubitLayer (S ⟨r.val, by omega⟩)).matrix).reverse.prod) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ m ih =>
      intro _ hm
      cases m with
      | zero =>
        have htake : C.layers.take 1 = [C.layers[0]'(by omega)] := by
          simpa using List.take_succ_eq_append_getElem (l := C.layers) (i := 0) (by omega)
        rw [htake]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.ofFn_succ,
          List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons,
          List.prod_nil, mul_one, Fin.val_zero, Nat.add_sub_cancel]
        have hS0 : S ⟨0, hm⟩ = fun q => axisToZ (axis ⟨0, hm⟩ q) * f ⟨0, hm⟩ q := by
          funext q; simp [S]
        rw [hS0, hLmat ⟨0, hm⟩, mul_assoc]
      | succ m' =>
        have htake : C.layers.take (m' + 2) =
            C.layers.take (m' + 1) ++ [C.layers[m' + 1]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [htake, List.flatten_append, Circuit.matrix_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, ih (by omega) (by omega)]
        conv_rhs =>
          rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
            List.prod_append, List.prod_singleton]
        have hSm : (singleQubitLayer (S ⟨m' + 1, hm⟩)).matrix =
            (singleQubitLayer fun q => axisToZ (axis ⟨m' + 1, hm⟩ q) * f ⟨m' + 1, hm⟩ q).matrix *
            (singleQubitLayer fun q => (axisToZ (axis ⟨m', by omega⟩ q))⁻¹).matrix := by
          rw [singleQubitLayer_matrix_mul]
          rfl
        rw [hLmat ⟨m' + 1, hm⟩]
        simp only [Nat.add_sub_cancel, Fin.val_last, Fin.val_castSucc, hSm, mul_assoc]
  have hfull := hpref C.depth hd (le_refl _)
  have htake_all : C.layers.take C.depth = C.layers := by
    rw [hlen, List.take_length]
  rw [htake_all, ← LayeredCircuit.matrix_eq_flatten] at hfull
  exact hfull

end Papers.arxiv_2510_04921
