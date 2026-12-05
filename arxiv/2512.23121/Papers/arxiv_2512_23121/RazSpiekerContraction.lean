module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kacper Kluk, Jesper Nederlof, "Lower bounds
   on pure dynamic programming for connectivity problems on graphs of bounded path-width",
   arXiv:2512.23121, https://arxiv.org/abs/2512.23121. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23121.RazSpiekerMarginals

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Sequential `U`-Contraction for the Raz–Spieker Bound

This module establishes the 1-vertex and `T`-step sequential `U`-contraction inequalities for
symmetric 1-rectangles of $\mathcal{M}_m$:

* `Papers.arxiv_2512_23121.exists_one_step_contraction`: 1-vertex contraction reducing
  `rectDeficit` by `rowDeficit A u + rowDeficit B u` without increasing `totalCorr`.
* `Papers.arxiv_2512_23121.exists_T_step_contraction`: `T`-step sequential contraction reducing
  `totalCorr A + totalCorr B` by `(m - T) * ((avgCondEnt A 0 - avgCondEnt A T) +
  (avgCondEnt B 0 - avgCondEnt B T))` without increasing `rectDeficit`.
-/

public section

namespace Papers.arxiv_2512_23121

open Equiv Equiv.Perm Finset Nat

/-! ### Exact 1-vertex and `T`-step sequential `U`-contraction -/

/-- Equivalence removing a single coordinate `u` from `Fin (m + 1)`. -/
private noncomputable def finRemoveEquiv {m : ℕ} (u : Fin (m + 1)) :
    Fin m ≃ {x : Fin (m + 1) // x ≠ u} :=
  Equiv.ofBijective (fun i => ⟨u.succAbove i, Fin.succAbove_ne u i⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by
       obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx
       exact ⟨i, Subtype.ext hi⟩⟩

private lemma perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

/-- Restricting a permutation `a : Perm (Fin (m + 1))` with `a u = v₁` to `Perm (Fin m)`. -/
private noncomputable def restrictUV {m : ℕ} (u v₁ : Fin (m + 1))
    (a : Perm (Fin (m + 1))) (ha : a u = v₁) : Perm (Fin m) :=
  let eU := finRemoveEquiv u
  let eV := finRemoveEquiv v₁
  let f : {x : Fin (m + 1) // x ≠ u} ≃ {y : Fin (m + 1) // y ≠ v₁} :=
    { toFun := fun x => ⟨a x.1, fun h => x.2 (a.injective (h.trans ha.symm))⟩
      invFun := fun y => ⟨a⁻¹ y.1, fun h => y.2 (by
        have := congrArg a h; simpa [ha] using this)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp) }
  (eU.trans f).trans eV.symm

private lemma restrictUV_apply {m : ℕ} (u v₁ : Fin (m + 1)) (a : Perm (Fin (m + 1)))
    (ha : a u = v₁) (i : Fin m) :
    (finRemoveEquiv v₁ (restrictUV u v₁ a ha i)).1 = a (finRemoveEquiv u i).1 := by
  simp [restrictUV]

private lemma restrictUV_injective {m : ℕ} (u v₁ : Fin (m + 1))
    {a₁ a₂ : Perm (Fin (m + 1))} (h₁ : a₁ u = v₁) (h₂ : a₂ u = v₁)
    (heq : restrictUV u v₁ a₁ h₁ = restrictUV u v₁ a₂ h₂) : a₁ = a₂ := by
  apply Equiv.ext
  intro x
  by_cases hx : x = u
  · subst hx; rw [h₁, h₂]
  · set i := (finRemoveEquiv u).symm ⟨x, hx⟩
    have hi : (finRemoveEquiv u i).1 = x := by simp [i]
    have h1 := restrictUV_apply u v₁ a₁ h₁ i
    have h2 := restrictUV_apply u v₁ a₂ h₂ i
    rw [heq, hi] at h1
    rw [hi] at h2
    exact h1.symm.trans h2

/-- 1-vertex contraction preserves `singleCyclePerms`. -/
private lemma contractUV_singleCycle {m : ℕ} (hm : 1 ≤ m) (u v₁ v₂ : Fin (m + 1))
    {a b : Perm (Fin (m + 1))} (ha : a u = v₁) (hb : b u = v₂)
    (hab : b⁻¹ * a ∈ singleCyclePerms (m + 1)) :
    v₁ ≠ v₂ ∧
      let b_sw := Equiv.swap v₁ v₂ * b
      have hb_sw : b_sw u = v₁ := by simp [b_sw, hb]
      (restrictUV u v₁ b_sw hb_sw)⁻¹ * restrictUV u v₁ a ha ∈ singleCyclePerms m := by
  have hvne : v₁ ≠ v₂ := by
    intro hveq
    have hfix : (b⁻¹ * a) u = u := by
      rw [Equiv.Perm.mul_apply, ha, hveq, ← hb, perm_inv_apply]
    have hpow : ∀ z : ℤ, ((b⁻¹ * a) ^ z) u = u := by
      intro z
      induction z with
      | zero => simp
      | succ z ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred z ih =>
        have hinv : (b⁻¹ * a)⁻¹ u = u := (Equiv.Perm.inv_eq_iff_eq).mpr hfix.symm
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
    have hsc := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp hab
    let w : Fin (m + 1) := (finRemoveEquiv u ⟨0, hm⟩).1
    have hwu : w ≠ u := (finRemoveEquiv u ⟨0, hm⟩).2
    obtain ⟨z, hz⟩ := hsc u w
    rw [hpow z] at hz
    exact hwu hz.symm
  refine ⟨hvne, ?_⟩
  dsimp only
  set b_sw := Equiv.swap v₁ v₂ * b
  have hb_sw : b_sw u = v₁ := by simp [b_sw, hb]
  set a' := restrictUV u v₁ a ha
  set b' := restrictUV u v₁ b_sw hb_sw
  set g := b⁻¹ * a
  set g' := b'⁻¹ * a'
  have hstep : ∀ i : Fin m,
      (finRemoveEquiv u (g' i)).1 =
        if g (finRemoveEquiv u i).1 = u then g (g (finRemoveEquiv u i).1)
        else g (finRemoveEquiv u i).1 := by
    intro i
    have h1 : b_sw (finRemoveEquiv u (g' i)).1 = a (finRemoveEquiv u i).1 := by
      have hba := restrictUV_apply u v₁ b_sw hb_sw (g' i)
      have hgb : b' (g' i) = a' i := by simp [g']
      rw [hgb, restrictUV_apply u v₁ a ha i] at hba
      exact hba.symm
    have h2 : (finRemoveEquiv u (g' i)).1 = b_sw⁻¹ (a (finRemoveEquiv u i).1) := by
      rw [← h1, perm_inv_apply]
    have hsw : b_sw⁻¹ = b⁻¹ * Equiv.swap v₁ v₂ := by
      simp [b_sw, mul_inv_rev]
    rw [h2, hsw, Equiv.Perm.mul_apply]
    have hne_u : (finRemoveEquiv u i).1 ≠ u := (finRemoveEquiv u i).2
    have hne_v1 : a (finRemoveEquiv u i).1 ≠ v₁ := fun h =>
      hne_u (a.injective (h.trans ha.symm))
    by_cases hgu : g (finRemoveEquiv u i).1 = u
    · have hav2 : a (finRemoveEquiv u i).1 = v₂ := by
        have h := congrArg b hgu
        simpa [g, Equiv.Perm.mul_apply, hb] using h
      simp only [hgu, ↓reduceIte, hav2, Equiv.swap_apply_right, g, Equiv.Perm.mul_apply, ha]
    · have hne_v2 : a (finRemoveEquiv u i).1 ≠ v₂ := fun h => by
        apply hgu
        dsimp only [g]
        rw [Equiv.Perm.mul_apply, h, ← hb, perm_inv_apply]
      simp only [hgu, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne hne_v1 hne_v2]
      rfl
  refine (mem_singleCyclePerms_iff_sameCycle hm).mpr fun i j => ?_
  have hsc_g := (mem_singleCyclePerms_iff_sameCycle (by omega)).mp hab
  obtain ⟨z, hz⟩ := hsc_g (finRemoveEquiv u i).1 (finRemoveEquiv u j).1
  set n : ℕ := (z % (orderOf g : ℤ)).toNat
  have hn : (g ^ n) (finRemoveEquiv u i).1 = (finRemoveEquiv u j).1 := by
    have hpos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
    have hnn : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z hpos.ne'
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf, hz]
  suffices h : ∀ (t : ℕ) (x : Fin m), (g ^ t) (finRemoveEquiv u x).1 = (finRemoveEquiv u j).1 →
      g'.SameCycle x j from h n i hn
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro x hxt
    rcases t with _ | t
    · simp only [pow_zero, Equiv.Perm.one_apply] at hxt
      have hxj : x = j := (finRemoveEquiv u).injective (Subtype.ext hxt)
      subst hxj
      exact Equiv.Perm.SameCycle.refl g' x
    · by_cases h0 : g (finRemoveEquiv u x).1 = u
      · rcases t with _ | t
        · rw [pow_one] at hxt
          exact ((finRemoveEquiv u j).2 (hxt.symm.trans h0)).elim
        · have hgx : (finRemoveEquiv u (g' x)).1 = g (g (finRemoveEquiv u x).1) := by
            rw [hstep x]; simp only [h0, ↓reduceIte]
          have hnext : (g ^ t) (finRemoveEquiv u (g' x)).1 = (finRemoveEquiv u j).1 := by
            rw [hgx]
            simpa [pow_succ, Equiv.Perm.mul_apply] using hxt
          exact (Equiv.Perm.SameCycle.symm ⟨-1, by simp⟩).trans (ih t (by omega) (g' x) hnext)
      · have hgx : (finRemoveEquiv u (g' x)).1 = g (finRemoveEquiv u x).1 := by
          rw [hstep x]; simp only [h0, ↓reduceIte]
        have hnext : (g ^ t) (finRemoveEquiv u (g' x)).1 = (finRemoveEquiv u j).1 := by
          rw [hgx]
          simpa [pow_succ, Equiv.Perm.mul_apply] using hxt
        exact (Equiv.Perm.SameCycle.symm ⟨-1, by simp⟩).trans (ih t (by omega) (g' x) hnext)

/-- Conditional set deficit after fixing an injective `T`-tuple `w : Fin T → Fin m`. -/
noncomputable def condSetDeficit {m T : ℕ} (A : Finset (Perm (Fin m)))
    (w : Fin T → Fin m) : ℝ :=
  ∑ v : Fin T → Fin m,
    tupleMarg A w v * (Real.log ((m - T)! : ℝ) - Real.log ((permSlice A w v).card : ℝ))

/-- Conditional marginal of `a(x)` inside the slice `permSlice A w v`. -/
noncomputable def condSliceMarg {m T : ℕ} (A : Finset (Perm (Fin m)))
    (w : Fin T → Fin m) (v : Fin T → Fin m) (x y : Fin m) : ℝ :=
  (((permSlice A w v).filter fun a => a x = y).card : ℝ) / ((permSlice A w v).card : ℝ)

/-- Conditional total correlation after fixing an injective `T`-tuple `w : Fin T → Fin m`. -/
noncomputable def condTotalCorr {m T : ℕ} (A : Finset (Perm (Fin m)))
    (w : Fin T → Fin m) : ℝ :=
  ∑ v : Fin T → Fin m,
    tupleMarg A w v *
      ((∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
          finEntropy (condSliceMarg A w v x)) - Real.log ((permSlice A w v).card : ℝ))

/-- Entropy of a distribution supported on `{y // y ≠ v₀}` is preserved under bijective relabeling
by `σ : Perm (Fin (m + 1))` with `σ v₀ = v₁` followed by `(finRemoveEquiv v₁).symm`. -/
private lemma finEntropy_relabel_ne {m : ℕ} (v₀ v₁ : Fin (m + 1))
    (σ : Perm (Fin (m + 1))) (hσ : σ v₀ = v₁)
    {p : Fin (m + 1) → ℝ} (hp0 : p v₀ = 0) :
    finEntropy (fun y' : Fin m => p (σ⁻¹ (finRemoveEquiv v₁ y').1)) = finEntropy p := by
  let e : Fin m ≃ {y : Fin (m + 1) // y ≠ v₀} :=
    { toFun := fun y' => ⟨σ⁻¹ (finRemoveEquiv v₁ y').1, fun h =>
        (finRemoveEquiv v₁ y').2 (by
          have := congrArg σ h; simpa [hσ] using this)⟩
      invFun := fun y => (finRemoveEquiv v₁).symm ⟨σ y.1, fun h =>
        y.2 (σ.injective (h.trans hσ.symm))⟩
      left_inv := fun y' => by
        apply (finRemoveEquiv v₁).injective
        ext; simp
      right_inv := fun y => Subtype.ext (by simp) }
  have h1 : finEntropy (fun y' : Fin m => p (σ⁻¹ (finRemoveEquiv v₁ y').1)) =
      ∑ y : {y : Fin (m + 1) // y ≠ v₀}, -(p y.1 * Real.log (p y.1)) := by
    rw [finEntropy_eq_sum]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h1, finEntropy_eq_sum]
  have hsplit := Finset.add_sum_erase Finset.univ (fun y : Fin (m + 1) => -(p y * Real.log (p y)))
    (Finset.mem_univ v₀)
  rw [← hsplit, hp0, zero_mul, neg_zero, zero_add]
  symm
  refine Finset.sum_bij (fun y hy => ⟨y, (Finset.mem_erase.mp hy).1⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨y, hy⟩ _; exact ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

/-- Contraction image of a slice `A₀ ⊆ {a | a u = v₀}` via `σ` (`σ v₀ = v₁`) and `restrictUV`. -/
private noncomputable def contractSlice {m : ℕ} (u v₀ v₁ : Fin (m + 1))
    (σ : Perm (Fin (m + 1))) (hσ : σ v₀ = v₁)
    (A₀ : Finset (Perm (Fin (m + 1)))) (hA₀ : ∀ a ∈ A₀, a u = v₀) : Finset (Perm (Fin m)) :=
  A₀.attach.image fun a => restrictUV u v₁ (σ * a.1) (by simp [hA₀ a.1 a.2, hσ])

private lemma mem_contractSlice {m : ℕ} (u v₀ v₁ : Fin (m + 1))
    (σ : Perm (Fin (m + 1))) (hσ : σ v₀ = v₁)
    {A₀ : Finset (Perm (Fin (m + 1)))} (hA₀ : ∀ a ∈ A₀, a u = v₀) (a' : Perm (Fin m)) :
    a' ∈ contractSlice u v₀ v₁ σ hσ A₀ hA₀ ↔
      ∃ (a : Perm (Fin (m + 1))) (ha : a ∈ A₀),
        restrictUV u v₁ (σ * a) (by simp [hA₀ a ha, hσ]) = a' := by
  simp [contractSlice]

private lemma card_contractSlice {m : ℕ} (u v₀ v₁ : Fin (m + 1))
    (σ : Perm (Fin (m + 1))) (hσ : σ v₀ = v₁)
    {A₀ : Finset (Perm (Fin (m + 1)))} (hA₀ : ∀ a ∈ A₀, a u = v₀) :
    (contractSlice u v₀ v₁ σ hσ A₀ hA₀).card = A₀.card := by
  rw [contractSlice, Finset.card_image_of_injective, Finset.card_attach]
  intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
  have heq := restrictUV_injective u v₁ _ _ h
  exact Subtype.ext (mul_left_cancel heq)

/-- Tower property for `condSetDeficit` and `condTotalCorr` under 1-step slice contraction:
if `w 0 = u` and `w' i = eU⁻¹ (w i.succ)`, then the weighted expectation over `v₀ ~ permMarg A u`
of `condSetDeficit` (resp. `condTotalCorr`) on the contracted slice equals `condSetDeficit A w`
(resp. `condTotalCorr A w`) — independently of the target relabeling `(v₁, σ)`! -/
private lemma contractSlice_tower_identities {m T : ℕ}
    (u v₀ v₁ : Fin (m + 1)) (σ : Perm (Fin (m + 1))) (hσ : σ v₀ = v₁)
    {A : Finset (Perm (Fin (m + 1)))}
    (w : Fin (T + 1) → Fin (m + 1)) (hw_inj : Function.Injective w) (hw0 : w 0 = u) :
    let A₀ := A.filter fun a => a u = v₀
    have hA₀ : ∀ a ∈ A₀, a u = v₀ := fun _ ha => (Finset.mem_filter.mp ha).2
    let A' := contractSlice u v₀ v₁ σ hσ A₀ hA₀
    let w' : Fin T → Fin m := fun i =>
      (finRemoveEquiv u).symm ⟨w i.succ, fun h => Fin.succ_ne_zero i (hw_inj (h.trans hw0.symm))⟩
    (A₀.Nonempty →
      condSetDeficit A' w' =
        ∑ v_tail : Fin T → Fin (m + 1),
          (((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ) / (A₀.card : ℝ)) *
            (Real.log ((m - T)! : ℝ) -
              Real.log ((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ))) ∧
    (A₀.Nonempty →
      condTotalCorr A' w' =
        ∑ v_tail : Fin T → Fin (m + 1),
          (((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ) / (A₀.card : ℝ)) *
            ((∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) => ∀ i : Fin (T + 1), w i ≠ x),
                finEntropy (condSliceMarg A w (Fin.cons v₀ v_tail) x)) -
              Real.log ((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ))) := by
  classical
  intro A₀ hA₀ A' w'
  have hA'_card : A'.card = A₀.card := card_contractSlice u v₀ v₁ σ hσ hA₀
  have hw'_eq : ∀ i : Fin T, (finRemoveEquiv u (w' i)).1 = w i.succ := fun i => by
    simp [w']
  let liftV (v' : Fin T → Fin m) : Fin T → Fin (m + 1) :=
    fun i => σ⁻¹ (finRemoveEquiv v₁ (v' i)).1
  have hliftV_inj : Function.Injective liftV := by
    intro v₁' v₂' h
    funext i
    have hi := congrFun h i
    exact (finRemoveEquiv v₁).injective (Subtype.ext (σ⁻¹.injective hi))
  have hliftV_ne : ∀ v' i, liftV v' i ≠ v₀ := fun v' i h =>
    (finRemoveEquiv v₁ (v' i)).2 (by have := congrArg σ h; simpa [liftV, hσ] using this)
  have hslice_bij : ∀ (v' : Fin T → Fin m),
      (permSlice A' w' v').card = (permSlice A w (Fin.cons v₀ (liftV v'))).card := by
    intro v'
    symm
    refine Finset.card_bij
      (fun a ha => restrictUV u v₁ (σ * a) (by
        have h0 := (mem_permSlice.mp ha).2 0
        rw [hw0, Fin.cons_zero] at h0
        simp [h0, hσ])) ?_ ?_ ?_
    · intro a ha
      have haA := (mem_permSlice.mp ha).1
      have hav := (mem_permSlice.mp ha).2
      have ha0 : a u = v₀ := by simpa [hw0] using hav 0
      refine mem_permSlice.mpr ⟨(mem_contractSlice u v₀ v₁ σ hσ hA₀ _).mpr
        ⟨a, Finset.mem_filter.mpr ⟨haA, ha0⟩, rfl⟩, fun i => ?_⟩
      apply (finRemoveEquiv v₁).injective
      ext
      rw [restrictUV_apply, hw'_eq i, Equiv.Perm.mul_apply]
      have hi := hav i.succ
      rw [Fin.cons_succ] at hi
      simp [hi, liftV]
    · intro a₁ _ a₂ _ h
      exact mul_left_cancel (restrictUV_injective u v₁ _ _ h)
    · intro a' ha'
      have ha'A := (mem_permSlice.mp ha').1
      have ha'v := (mem_permSlice.mp ha').2
      obtain ⟨a, ha₀, rfl⟩ := (mem_contractSlice u v₀ v₁ σ hσ hA₀ a').mp ha'A
      have haA : a ∈ A := (Finset.mem_filter.mp ha₀).1
      have hau : a u = v₀ := (Finset.mem_filter.mp ha₀).2
      refine ⟨a, mem_permSlice.mpr ⟨haA, fun i => ?_⟩, rfl⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [hw0, hau]
      · simp only [Fin.cons_succ, liftV]
        have hi := ha'v i'
        have happ := restrictUV_apply u v₁ (σ * a) (by simp [hau, hσ]) (w' i')
        rw [hi, hw'_eq i', Equiv.Perm.mul_apply] at happ
        exact (Equiv.Perm.eq_inv_iff_eq).mpr happ.symm
  have hzero_off : ∀ v_tail : Fin T → Fin (m + 1), (∃ i, v_tail i = v₀) →
      permSlice A w (Fin.cons v₀ v_tail) = ∅ := by
    rintro v_tail ⟨i, hi⟩
    rw [permSlice_eq_empty_iff]
    intro a _ ha
    have h0 : a (w 0) = v₀ := by simpa using ha 0
    have hs : a (w i.succ) = v₀ := by simpa [hi] using ha i.succ
    exact Fin.succ_ne_zero i (hw_inj (a.injective (hs.trans h0.symm)))
  have hsum_lift : ∀ F : (Fin T → Fin (m + 1)) → ℝ,
      (∀ v_tail, permSlice A w (Fin.cons v₀ v_tail) = ∅ → F v_tail = 0) →
      ∑ v' : Fin T → Fin m, F (liftV v') = ∑ v_tail : Fin T → Fin (m + 1), F v_tail := by
    intro F hF0
    rw [← Finset.sum_image (f := F) (g := liftV) (s := Finset.univ)
      (fun x _ y _ h => hliftV_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun v_tail _ hnot => ?_
    apply hF0
    apply hzero_off
    by_contra hall
    push Not at hall
    apply hnot
    rw [Finset.mem_image]
    refine ⟨fun i => (finRemoveEquiv v₁).symm ⟨σ (v_tail i), fun h =>
        hall i (σ.injective (h.trans hσ.symm))⟩, Finset.mem_univ _, ?_⟩
    funext i; simp [liftV]
  constructor
  · intro _
    rw [condSetDeficit, ← hsum_lift
      (fun v_tail => (((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ) / (A₀.card : ℝ)) *
        (Real.log ((m - T)! : ℝ) - Real.log ((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ)))
      (fun v_tail hem => by simp [hem])]
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp only [tupleMarg_apply, hA'_card, hslice_bij v']
  · intro _
    rw [condTotalCorr, ← hsum_lift
      (fun v_tail => (((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ) / (A₀.card : ℝ)) *
        ((∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) => ∀ i : Fin (T + 1), w i ≠ x),
            finEntropy (condSliceMarg A w (Fin.cons v₀ v_tail) x)) -
          Real.log ((permSlice A w (Fin.cons v₀ v_tail)).card : ℝ)))
      (fun v_tail hem => by simp [hem])]
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp only [tupleMarg_apply, hA'_card, hslice_bij v']
    congr 2
    refine Finset.sum_bij (fun x' _ => (finRemoveEquiv u x').1) ?_ ?_ ?_ ?_
    · intro x' hx'
      have hne : ∀ i : Fin T, w' i ≠ x' := (Finset.mem_filter.mp hx').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [hw0]; exact (finRemoveEquiv u x').2.symm
      · intro heq
        apply hne i'
        apply (finRemoveEquiv u).injective
        exact Subtype.ext ((hw'_eq i').trans heq)
    · intro x₁' _ x₂' _ h
      exact (finRemoveEquiv u).injective (Subtype.ext h)
    · intro x hx
      have hne : ∀ i : Fin (T + 1), w i ≠ x := (Finset.mem_filter.mp hx).2
      have hxu : x ≠ u := by rw [← hw0]; exact (hne 0).symm
      refine ⟨(finRemoveEquiv u).symm ⟨x, hxu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i heq => hne i.succ ?_⟩, by simp⟩
      have h := congrArg (fun z => (finRemoveEquiv u z).1) heq
      simpa [hw'_eq i] using h
    · intro x' _
      set x : Fin (m + 1) := (finRemoveEquiv u x').1
      have hxu : x ≠ u := (finRemoveEquiv u x').2
      have hp0 : condSliceMarg A w (Fin.cons v₀ (liftV v')) x v₀ = 0 := by
        dsimp only [condSliceMarg]
        have hem : ((permSlice A w (Fin.cons v₀ (liftV v'))).filter fun a => a x = v₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a ha hax
          have h0 : a u = v₀ := by simpa [hw0] using (mem_permSlice.mp ha).2 0
          exact hxu (a.injective (hax.trans h0.symm))
        simp [hem]
      rw [← finEntropy_relabel_ne v₀ v₁ σ hσ hp0]
      congr 1; funext y'
      dsimp only [condSliceMarg]
      rw [hslice_bij v']
      congr 2
      symm
      refine Finset.card_bij
        (fun a ha => restrictUV u v₁ (σ * a) (by
          have h0 := (mem_permSlice.mp (Finset.mem_filter.mp ha).1).2 0
          rw [hw0, Fin.cons_zero] at h0
          simp [h0, hσ])) ?_ ?_ ?_
      · intro a ha
        have haS := (Finset.mem_filter.mp ha).1
        have hax := (Finset.mem_filter.mp ha).2
        have haA := (mem_permSlice.mp haS).1
        have hav := (mem_permSlice.mp haS).2
        have ha0 : a u = v₀ := by simpa [hw0] using hav 0
        refine Finset.mem_filter.mpr ⟨mem_permSlice.mpr
          ⟨(mem_contractSlice u v₀ v₁ σ hσ hA₀ _).mpr
            ⟨a, Finset.mem_filter.mpr ⟨haA, ha0⟩, rfl⟩, fun i => ?_⟩, ?_⟩
        · apply (finRemoveEquiv v₁).injective; ext
          rw [restrictUV_apply, hw'_eq i, Equiv.Perm.mul_apply]
          have hi := hav i.succ; rw [Fin.cons_succ] at hi; simp [hi, liftV]
        · apply (finRemoveEquiv v₁).injective; ext
          rw [restrictUV_apply, Equiv.Perm.mul_apply, hax]
          simp
      · intro a₁ _ a₂ _ h
        exact mul_left_cancel (restrictUV_injective u v₁ _ _ h)
      · intro a' ha'
        have ha'S := (Finset.mem_filter.mp ha').1
        have ha'x := (Finset.mem_filter.mp ha').2
        have ha'A := (mem_permSlice.mp ha'S).1
        have ha'v := (mem_permSlice.mp ha'S).2
        obtain ⟨a, ha₀, rfl⟩ := (mem_contractSlice u v₀ v₁ σ hσ hA₀ a').mp ha'A
        have haA : a ∈ A := (Finset.mem_filter.mp ha₀).1
        have hau : a u = v₀ := (Finset.mem_filter.mp ha₀).2
        refine ⟨a, Finset.mem_filter.mpr ⟨mem_permSlice.mpr ⟨haA, fun i => ?_⟩, ?_⟩, rfl⟩
        · refine Fin.cases ?_ (fun i' => ?_) i
          · simp [hw0, hau]
          · simp only [Fin.cons_succ, liftV]
            have hi := ha'v i'
            have happ := restrictUV_apply u v₁ (σ * a) (by simp [hau, hσ]) (w' i')
            rw [hi, hw'_eq i', Equiv.Perm.mul_apply] at happ
            exact (Equiv.Perm.eq_inv_iff_eq).mpr happ.symm
        · have happ := restrictUV_apply u v₁ (σ * a) (by simp [hau, hσ]) x'
          rw [ha'x, Equiv.Perm.mul_apply] at happ
          exact (Equiv.Perm.eq_inv_iff_eq).mpr happ.symm

private theorem exists_multi_step_contraction_add :
    ∀ (T : ℕ) {m : ℕ} (_ : 1 ≤ m)
      {A B : Finset (Perm (Fin (m + T)))} (_ : A.Nonempty) (_ : B.Nonempty)
      (_ : IsSymMatchingRect A B)
      (w : Fin T → Fin (m + T)) (_ : Function.Injective w)
      {c₁ c₂ : ℝ} (_ : 0 ≤ c₁) (_ : 0 ≤ c₂),
      ∃ A' B' : Finset (Perm (Fin m)),
        A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
        c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B') ≤
          c₁ * (condSetDeficit A w + condSetDeficit B w) +
          c₂ * (condTotalCorr A w + condTotalCorr B w)
  | 0, m, _, A, B, hA, hB, hR, w, _, c₁, c₂, _, _ => by
    have hD : ∀ (S : Finset (Perm (Fin m))), S.Nonempty → condSetDeficit S w = setDeficit S := by
      intro S hS
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      rw [condSetDeficit, Fintype.sum_unique]
      have hsl : permSlice S w default = S := by ext a; simp [mem_permSlice]
      simp [tupleMarg_apply, hsl, div_self hSpos.ne', setDeficit_eq_sub]
    have hC : ∀ (S : Finset (Perm (Fin m))), S.Nonempty → condTotalCorr S w = totalCorr S := by
      intro S hS
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      rw [condTotalCorr, Fintype.sum_unique]
      have hsl : permSlice S w default = S := by ext a; simp [mem_permSlice]
      have hmarg : ∀ x : Fin m, condSliceMarg S w default x = permMarg S x := by
        intro x; funext y; simp [condSliceMarg, permMarg_apply, hsl]
      simp [tupleMarg_apply, hsl, div_self hSpos.ne', hmarg, totalCorr_eq_sub]
    refine ⟨A, B, hA, hB, hR, ?_⟩
    rw [hD A hA, hD B hB, hC A hA, hC B hB, rectDeficit_eq_add]
  | T + 1, m, hm, A, B, hA, hB, hR, w, hw, c₁, c₂, hc₁, hc₂ => by
    classical
    have hm'1 : 1 ≤ m + T := by omega
    set u : Fin (m + T + 1) := w 0
    let w' : Fin T → Fin (m + T) := fun i =>
      (finRemoveEquiv u).symm ⟨w i.succ, fun h => Fin.succ_ne_zero i (hw (h.trans rfl))⟩
    have hw'_inj : Function.Injective w' := by
      intro i j hij
      have h1 := congrArg (fun z => (finRemoveEquiv u z).1) hij
      simp only [w', Equiv.apply_symm_apply] at h1
      exact Fin.succ_injective _ (hw h1)
    let suppA : Finset (Fin (m + T + 1)) :=
      Finset.univ.filter fun v => (A.filter fun a => a u = v).Nonempty
    let suppB : Finset (Fin (m + T + 1)) :=
      Finset.univ.filter fun v => (B.filter fun b => b u = v).Nonempty
    have hsuppA_ne : suppA.Nonempty := by
      obtain ⟨a, ha⟩ := hA
      exact ⟨a u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩⟩⟩
    have hsuppB_ne : suppB.Nonempty := by
      obtain ⟨b, hb⟩ := hB
      exact ⟨b u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩⟩⟩
    let rhs (S : Finset (Perm (Fin (m + T + 1)))) (v₀ : Fin (m + T + 1)) : ℝ :=
      let S₀ := S.filter fun a => a u = v₀
      c₁ * (∑ v_tail : Fin T → Fin (m + T + 1),
          (((permSlice S w (Fin.cons v₀ v_tail)).card : ℝ) / (S₀.card : ℝ)) *
            (Real.log (((m + T) - T)! : ℝ) -
              Real.log ((permSlice S w (Fin.cons v₀ v_tail)).card : ℝ))) +
      c₂ * (∑ v_tail : Fin T → Fin (m + T + 1),
          (((permSlice S w (Fin.cons v₀ v_tail)).card : ℝ) / (S₀.card : ℝ)) *
            ((∑ x ∈ Finset.univ.filter
                (fun x : Fin (m + T + 1) => ∀ i : Fin (T + 1), w i ≠ x),
                finEntropy (condSliceMarg S w (Fin.cons v₀ v_tail) x)) -
              Real.log ((permSlice S w (Fin.cons v₀ v_tail)).card : ℝ)))
    have hstep_pair : ∀ v₁ ∈ suppA, ∀ v₂ ∈ suppB,
        ∃ A' B' : Finset (Perm (Fin m)),
          A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
          c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B') ≤
            rhs A v₁ + rhs B v₂ := by
      intro v₁ hv₁ v₂ hv₂
      have hA₀_ne : (A.filter fun a => a u = v₁).Nonempty := (Finset.mem_filter.mp hv₁).2
      have hB₀_ne : (B.filter fun b => b u = v₂).Nonempty := (Finset.mem_filter.mp hv₂).2
      let A₀ := A.filter fun a => a u = v₁
      let B₀ := B.filter fun b => b u = v₂
      have hA₀ : ∀ a ∈ A₀, a u = v₁ := fun _ ha => (Finset.mem_filter.mp ha).2
      have hB₀ : ∀ b ∈ B₀, b u = v₂ := fun _ hb => (Finset.mem_filter.mp hb).2
      let A₁ := contractSlice u v₁ v₁ 1 (Equiv.Perm.one_apply v₁) A₀ hA₀
      let B₁ := contractSlice u v₂ v₁ (Equiv.swap v₁ v₂) (Equiv.swap_apply_right v₁ v₂) B₀ hB₀
      have hA₁_ne : A₁.Nonempty := by
        dsimp only [A₁]; rw [← Finset.card_pos, card_contractSlice]; exact hA₀_ne.card_pos
      have hB₁_ne : B₁.Nonempty := by
        dsimp only [B₁]; rw [← Finset.card_pos, card_contractSlice]; exact hB₀_ne.card_pos
      have hR₁ : IsSymMatchingRect A₁ B₁ := by
        intro a' ha' b' hb'
        obtain ⟨a, ha₀, rfl⟩ :=
          (mem_contractSlice u v₁ v₁ 1 (Equiv.Perm.one_apply v₁) hA₀ a').mp ha'
        obtain ⟨b, hb₀, rfl⟩ :=
          (mem_contractSlice u v₂ v₁ (Equiv.swap v₁ v₂)
            (Equiv.swap_apply_right v₁ v₂) hB₀ b').mp hb'
        have haA : a ∈ A := (Finset.mem_filter.mp ha₀).1
        have hbB : b ∈ B := (Finset.mem_filter.mp hb₀).1
        have hau : a u = v₁ := (Finset.mem_filter.mp ha₀).2
        have hbu : b u = v₂ := (Finset.mem_filter.mp hb₀).2
        have hsc := (contractUV_singleCycle hm'1 u v₁ v₂ hau hbu (hR a haA b hbB)).2
        simpa using hsc
      obtain ⟨A', B', hA', hB', hR', hpot⟩ :=
        exists_multi_step_contraction_add T hm hA₁_ne hB₁_ne hR₁ w' hw'_inj hc₁ hc₂
      have htwA := contractSlice_tower_identities u v₁ v₁ 1 (Equiv.Perm.one_apply v₁)
        (A := A) w hw rfl
      have htwB := contractSlice_tower_identities u v₂ v₁ (Equiv.swap v₁ v₂)
        (Equiv.swap_apply_right v₁ v₂) (A := B) w hw rfl
      have hDA : condSetDeficit A₁ w' = _ := htwA.1 hA₀_ne
      have hCA : condTotalCorr A₁ w' = _ := htwA.2 hA₀_ne
      have hDB : condSetDeficit B₁ w' = _ := htwB.1 hB₀_ne
      have hCB : condTotalCorr B₁ w' = _ := htwB.2 hB₀_ne
      refine ⟨A', B', hA', hB', hR', ?_⟩
      refine hpot.trans (le_of_eq ?_)
      rw [hDA, hCA, hDB, hCB]
      dsimp only [rhs]
      ring
    have hexp_side : ∀ (S : Finset (Perm (Fin (m + T + 1)))) (hS : S.Nonempty),
        ∑ v₀ : Fin (m + T + 1), permMarg S u v₀ * rhs S v₀ =
        c₁ * condSetDeficit S w + c₂ * condTotalCorr S w := by
      intro S hS
      dsimp only [rhs]
      have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      have hprod_marg : ∀ (v₀ : Fin (m + T + 1)) (v_tail : Fin T → Fin (m + T + 1)),
          permMarg S u v₀ * (((permSlice S w (Fin.cons v₀ v_tail)).card : ℝ) /
            ((S.filter fun a => a u = v₀).card : ℝ)) =
          tupleMarg S w (Fin.cons v₀ v_tail) := by
        intro v₀ v_tail
        by_cases h0 : (S.filter fun a => a u = v₀).card = 0
        · have hem : permSlice S w (Fin.cons v₀ v_tail) = ∅ := by
            rw [permSlice_eq_empty_iff]
            intro a ha hav
            have hmem : a ∈ S.filter fun a => a u = v₀ :=
              Finset.mem_filter.mpr ⟨ha, by simpa [u] using hav 0⟩
            have hpos := Finset.card_pos.mpr ⟨a, hmem⟩
            omega
          simp [permMarg_apply, tupleMarg_apply, h0, hem]
        · have h0pos : (0 : ℝ) < ((S.filter fun a => a u = v₀).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          rw [permMarg_apply, tupleMarg_apply]
          field_simp [h0pos.ne', hSpos.ne']
      let eCons : (Fin (m + T + 1) × (Fin T → Fin (m + T + 1))) ≃
          (Fin (T + 1) → Fin (m + T + 1)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun v => (v 0, fun i => v i.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> simp
          right_inv := fun v => by
            funext i; refine Fin.cases ?_ (fun i' => ?_) i <;> simp }
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [condSetDeficit, Finset.mul_sum, ← Fintype.sum_equiv eCons _ _ (fun _ => rfl),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₀ _ => ?_
        rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_tail _ => ?_
        have hsub1 : m + T - T = m := by omega
        have hsub2 : m + T + 1 - (T + 1) = m := by omega
        simp only [eCons, Equiv.coe_fn_mk]
        rw [hsub1, hsub2, ← hprod_marg v₀ v_tail]
        ring
      · rw [condTotalCorr, Finset.mul_sum, ← Fintype.sum_equiv eCons _ _ (fun _ => rfl),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v₀ _ => ?_
        rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v_tail _ => ?_
        simp only [eCons, Equiv.coe_fn_mk]
        rw [← hprod_marg v₀ v_tail]
        ring
    have hex_v1 : ∃ v₁ ∈ suppA, rhs A v₁ ≤ ∑ v : Fin (m + T + 1), permMarg A u v * rhs A v := by
      by_contra hall
      push Not at hall
      have hgt : ∑ v : Fin (m + T + 1), permMarg A u v * rhs A v <
          ∑ v : Fin (m + T + 1), permMarg A u v * rhs A v := by
        calc ∑ v : Fin (m + T + 1), permMarg A u v * rhs A v
            = ∑ v ∈ suppA, permMarg A u v * rhs A v := by
              rw [← Finset.sum_subset (Finset.subset_univ suppA)]
              intro v _ hv
              have hem : (A.filter fun a => a u = v) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp fun hne =>
                  hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [permMarg_apply, hem]
          _ > ∑ v ∈ suppA,
                permMarg A u v * (∑ w' : Fin (m + T + 1), permMarg A u w' * rhs A w') := by
              refine Finset.sum_lt_sum_of_nonempty hsuppA_ne fun v hv => ?_
              have hne : (A.filter fun a => a u = v).Nonempty := (Finset.mem_filter.mp hv).2
              have hp_pos : 0 < permMarg A u v := by
                rw [permMarg_apply]
                exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr hA.card_pos)
              exact mul_lt_mul_of_pos_left (hall v hv) hp_pos
          _ = (∑ v ∈ suppA, permMarg A u v) *
                (∑ w' : Fin (m + T + 1), permMarg A u w' * rhs A w') :=
              (Finset.sum_mul ..).symm
          _ = 1 * (∑ w' : Fin (m + T + 1), permMarg A u w' * rhs A w') := by
              congr 1
              rw [← sum_permMarg_right hA u]
              refine Finset.sum_subset (Finset.subset_univ suppA) fun v _ hv => ?_
              have hem : (A.filter fun a => a u = v) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp fun hne =>
                  hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [permMarg_apply, hem]
          _ = ∑ w' : Fin (m + T + 1), permMarg A u w' * rhs A w' := one_mul _
      exact lt_irrefl _ hgt
    have hex_v2 : ∃ v₂ ∈ suppB, rhs B v₂ ≤ ∑ v : Fin (m + T + 1), permMarg B u v * rhs B v := by
      by_contra hall
      push Not at hall
      have hgt : ∑ v : Fin (m + T + 1), permMarg B u v * rhs B v <
          ∑ v : Fin (m + T + 1), permMarg B u v * rhs B v := by
        calc ∑ v : Fin (m + T + 1), permMarg B u v * rhs B v
            = ∑ v ∈ suppB, permMarg B u v * rhs B v := by
              rw [← Finset.sum_subset (Finset.subset_univ suppB)]
              intro v _ hv
              have hem : (B.filter fun b => b u = v) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp fun hne =>
                  hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [permMarg_apply, hem]
          _ > ∑ v ∈ suppB,
                permMarg B u v * (∑ w' : Fin (m + T + 1), permMarg B u w' * rhs B w') := by
              refine Finset.sum_lt_sum_of_nonempty hsuppB_ne fun v hv => ?_
              have hne : (B.filter fun b => b u = v).Nonempty := (Finset.mem_filter.mp hv).2
              have hp_pos : 0 < permMarg B u v := by
                rw [permMarg_apply]
                exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr hB.card_pos)
              exact mul_lt_mul_of_pos_left (hall v hv) hp_pos
          _ = (∑ v ∈ suppB, permMarg B u v) *
                (∑ w' : Fin (m + T + 1), permMarg B u w' * rhs B w') :=
              (Finset.sum_mul ..).symm
          _ = 1 * (∑ w' : Fin (m + T + 1), permMarg B u w' * rhs B w') := by
              congr 1
              rw [← sum_permMarg_right hB u]
              refine Finset.sum_subset (Finset.subset_univ suppB) fun v _ hv => ?_
              have hem : (B.filter fun b => b u = v) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp fun hne =>
                  hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              simp [permMarg_apply, hem]
          _ = ∑ w' : Fin (m + T + 1), permMarg B u w' * rhs B w' := one_mul _
      exact lt_irrefl _ hgt
    obtain ⟨v₁, hv₁, hle1⟩ := hex_v1
    obtain ⟨v₂, hv₂, hle2⟩ := hex_v2
    obtain ⟨A', B', hA', hB', hR', hpot⟩ := hstep_pair v₁ hv₁ v₂ hv₂
    refine ⟨A', B', hA', hB', hR', ?_⟩
    calc c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B')
        ≤ rhs A v₁ + rhs B v₂ := hpot
      _ ≤ (∑ v : Fin (m + T + 1), permMarg A u v * rhs A v) +
            (∑ v : Fin (m + T + 1), permMarg B u v * rhs B v) := add_le_add hle1 hle2
      _ = (c₁ * condSetDeficit A w + c₂ * condTotalCorr A w) +
            (c₁ * condSetDeficit B w + c₂ * condTotalCorr B w) := by
          rw [hexp_side A hA, hexp_side B hB]
      _ = c₁ * (condSetDeficit A w + condSetDeficit B w) +
            c₂ * (condTotalCorr A w + condTotalCorr B w) := by ring

/-- Sequential `T`-step contraction along an injective `w : Fin T → Fin m` (`T < m`):
there exists a nonempty contracted 1-rectangle `(A', B')` on `Fin (m - T)` achieving at most the
conditional weighted potential `c₁ * (condSetDeficit A w + condSetDeficit B w) + c₂ *
(condTotalCorr A w + condTotalCorr B w)`. -/
theorem exists_multi_step_contraction (T : ℕ) {m : ℕ} (hTm : T < m)
    {A B : Finset (Perm (Fin m))} (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : IsSymMatchingRect A B)
    (w : Fin T → Fin m) (hw : Function.Injective w)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ A' B' : Finset (Perm (Fin (m - T))),
      A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
      c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B') ≤
        c₁ * (condSetDeficit A w + condSetDeficit B w) +
        c₂ * (condTotalCorr A w + condTotalCorr B w) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + T := ⟨m - T, by omega⟩
  rw [Nat.add_sub_cancel]
  exact exists_multi_step_contraction_add T (by omega) hA hB hR w hw hc₁ hc₂

/-- Exact 1-step expectation of `setDeficit`: `∑ v, P(a u = v) * setDeficit(slice) = setDeficit -
rowDeficit`. -/
lemma sum_permMarg_mul_setDeficit_slice {m : ℕ} {A : Finset (Perm (Fin (m + 1)))}
    (hA : A.Nonempty) (u : Fin (m + 1)) :
    ∑ v : Fin (m + 1), permMarg A u v *
        (Real.log (m ! : ℝ) - Real.log ((A.filter fun a => a u = v).card : ℝ)) =
      setDeficit A - rowDeficit A u := by
  have hchain := log_card_eq_finEntropy_add_cond hA (fun a : Perm (Fin (m + 1)) => a u)
  dsimp only at hchain
  have hpf : (fun b => ((A.filter fun a => a u = b).card : ℝ) / (A.card : ℝ)) = permMarg A u :=
    funext fun _ => (permMarg_apply A u _).symm
  rw [hpf] at hchain
  simp_rw [← permMarg_apply] at hchain
  have hfac : Real.log (((m + 1)! : ℕ) : ℝ) = Real.log ((m + 1 : ℕ) : ℝ) + Real.log (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  rw [Finset.sum_congr rfl fun v _ => mul_sub _ _ _, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_permMarg_right hA u, one_mul, setDeficit_eq_sub, rowDeficit_eq_sub, hfac]
  linarith

/-- Exact 1-step expectation of `totalCorr`: non-increasing under 1-vertex conditioning. -/
lemma sum_permMarg_mul_totalCorr_slice_le {m : ℕ} {A : Finset (Perm (Fin (m + 1)))}
    (hA : A.Nonempty) (u : Fin (m + 1)) :
    ∑ v : Fin (m + 1), permMarg A u v *
        ((∑ x ∈ Finset.univ.erase u,
            finEntropy (fun y => (((A.filter fun a => a u = v).filter fun a => a x = y).card : ℝ) /
              ((A.filter fun a => a u = v).card : ℝ))) -
          Real.log ((A.filter fun a => a u = v).card : ℝ)) ≤
      totalCorr A := by
  have hchain := log_card_eq_finEntropy_add_cond hA (fun a : Perm (Fin (m + 1)) => a u)
  dsimp only at hchain
  have hpf : (fun b => ((A.filter fun a => a u = b).card : ℝ) / (A.card : ℝ)) = permMarg A u :=
    funext fun _ => (permMarg_apply A u _).symm
  rw [hpf] at hchain
  simp_rw [← permMarg_apply] at hchain
  have hsplit_sum : ∑ v : Fin (m + 1), permMarg A u v *
        ((∑ x ∈ Finset.univ.erase u,
            finEntropy (fun y => (((A.filter fun a => a u = v).filter fun a => a x = y).card : ℝ) /
              ((A.filter fun a => a u = v).card : ℝ))) -
          Real.log ((A.filter fun a => a u = v).card : ℝ)) =
      (∑ x ∈ Finset.univ.erase u, ∑ v : Fin (m + 1), permMarg A u v *
        finEntropy (fun y => (((A.filter fun a => a u = v).filter fun a => a x = y).card : ℝ) /
          ((A.filter fun a => a u = v).card : ℝ))) -
      (Real.log (A.card : ℝ) - finEntropy (permMarg A u)) := by
    rw [Finset.sum_congr rfl fun v _ => mul_sub _ _ _, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    · linarith
  rw [hsplit_sum, totalCorr_eq_sub]
  have htot_split : ∑ x : Fin (m + 1), finEntropy (permMarg A x) =
      finEntropy (permMarg A u) + ∑ x ∈ Finset.univ.erase u, finEntropy (permMarg A x) :=
    (Finset.add_sum_erase Finset.univ (fun x => finEntropy (permMarg A x)) (Finset.mem_univ u)).symm
  rw [htot_split]
  have hcond_le : ∀ x ∈ Finset.univ.erase u,
      ∑ v : Fin (m + 1), permMarg A u v *
        finEntropy (fun y => (((A.filter fun a => a u = v).filter fun a => a x = y).card : ℝ) /
          ((A.filter fun a => a u = v).card : ℝ)) ≤ finEntropy (permMarg A x) := by
    intro x _
    have hpair := finEntropy_push_pair hA (fun a : Perm (Fin (m + 1)) => a u)
      (fun a : Perm (Fin (m + 1)) => a x)
    dsimp only at hpair
    rw [hpf] at hpair
    simp_rw [← permMarg_apply] at hpair
    let u2 : Fin 2 → Fin (m + 1) := ![u, x]
    have hkl := tupleKL_nonneg hA u2
    rw [tupleKL_eq_sum_finEntropy_sub hA u2, Fin.sum_univ_two] at hkl
    simp only [u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hkl
    let e2 : (Fin (m + 1) × Fin (m + 1)) ≃ (Fin 2 → Fin (m + 1)) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun v => (v 0, v 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun v => by funext i; fin_cases i <;> rfl }
    have hEq2 : (fun p : Fin (m + 1) × Fin (m + 1) =>
        ((A.filter fun a => a u = p.1 ∧ a x = p.2).card : ℝ) / (A.card : ℝ)) =
        tupleMarg A u2 ∘ e2 := by
      funext ⟨v0, v1⟩
      simp only [Function.comp_apply, tupleMarg_apply, e2, Equiv.coe_fn_mk, u2]
      have hcard : (A.filter fun a => a u = v0 ∧ a x = v1).card =
          (permSlice A ![u, x] ![v0, v1]).card := by
        congr 1; ext a; simp [mem_permSlice, Fin.forall_fin_two]
      rw [hcard]
    rw [hEq2, finEntropy_comp_equiv e2] at hpair
    dsimp only [u2] at hpair
    simp_rw [← permMarg_apply]
    linarith
  have hsum_le := Finset.sum_le_sum hcond_le
  linarith

/-- Upper bound `condSetDeficit A w ≤ setDeficit A` for any injective `w : Fin T → Fin m`. -/
lemma condSetDeficit_le_setDeficit {m T : ℕ} (hTm : T ≤ m) {A : Finset (Perm (Fin m))}
    (hA : A.Nonempty) {w : Fin T → Fin m} (hw : Function.Injective w) :
    condSetDeficit A w ≤ setDeficit A := by
  have hchain := log_card_eq_finEntropy_add_cond hA
    (fun a : Perm (Fin m) => fun i : Fin T => a (w i))
  dsimp only at hchain
  have hfilt_eq : ∀ v : Fin T → Fin m,
      (A.filter fun a => (fun i : Fin T => a (w i)) = v) = permSlice A w v := by
    intro v; ext a; simp [mem_permSlice, funext_iff]
  simp_rw [hfilt_eq] at hchain
  have htm : (fun b => ((permSlice A w b).card : ℝ) / (A.card : ℝ)) = tupleMarg A w :=
    funext fun _ => (tupleMarg_apply A w _).symm
  rw [htm] at hchain
  simp_rw [← tupleMarg_apply] at hchain
  have hsupp : ∀ v : Fin T → Fin m, v ∉ injTuples m T → tupleMarg A w v = 0 := by
    intro v hv
    have hni : ¬ Function.Injective v := fun h => hv (mem_injTuples.mpr h)
    have hem : permSlice A w v = ∅ := by
      rw [permSlice_eq_empty_iff]
      intro a _ ha
      apply hni
      intro i j hij
      exact hw (a.injective (by rw [ha i, ha j, hij]))
    simp [tupleMarg_apply, hem]
  have hne_inj : (injTuples m T).Nonempty := Finset.card_pos.mp (card_injTuples_pos hTm)
  have hH_le : finEntropy (tupleMarg A w) ≤ Real.log (m.descFactorial T : ℝ) := by
    rw [← card_injTuples]
    exact finEntropy_le_log_support (tupleMarg_nonneg A w) (sum_tupleMarg hA w) hsupp hne_inj
  have hdesc_nat : ∀ k ≤ m, m.descFactorial k * (m - k)! = m ! := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ]
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hfac : (m - k)! = (m - k) * (m - (k + 1))! := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      calc (m - k) * m.descFactorial k * (m - (k + 1))!
          = m.descFactorial k * ((m - k) * (m - (k + 1))!) := by ring
        _ = m.descFactorial k * (m - k)! := by rw [← hfac]
        _ = m ! := ih (by omega)
  have hdesc : (m.descFactorial T : ℝ) * ((m - T)! : ℝ) = (m ! : ℝ) := by
    exact_mod_cast hdesc_nat T hTm
  have hlog_desc : Real.log (m.descFactorial T : ℝ) =
      Real.log (m ! : ℝ) - Real.log ((m - T)! : ℝ) := by
    have h1 : (0 : ℝ) < (m.descFactorial T : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hTm)
    have h2 : (0 : ℝ) < ((m - T)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h := congrArg Real.log hdesc
    rw [Real.log_mul h1.ne' h2.ne'] at h
    linarith
  rw [condSetDeficit, Finset.sum_congr rfl fun v _ => mul_sub _ _ _, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_tupleMarg hA w, one_mul, setDeficit_eq_sub]
  linarith

/-- Exact 1-step contraction: decreases weighted `rectDeficit` by `c₁ * (rowDeficit A u +
rowDeficit B u)` without increasing `totalCorr`. -/
theorem exists_one_step_contraction {m : ℕ} (hm : 2 ≤ m)
    {A B : Finset (Perm (Fin m))} (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : IsSymMatchingRect A B) (u : Fin m)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ A' B' : Finset (Perm (Fin (m - 1))),
      A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
      c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B') ≤
        c₁ * (rectDeficit A B - rowDeficit A u - rowDeficit B u) +
        c₂ * (totalCorr A + totalCorr B) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let w : Fin 1 → Fin (m' + 1) := fun _ => u
  have hw : Function.Injective w := fun i j _ => Subsingleton.elim i j
  obtain ⟨A', B', hA', hB', hR', hpot⟩ :=
    exists_multi_step_contraction 1 (by omega) hA hB hR w hw hc₁ hc₂
  have hD : ∀ (S : Finset (Perm (Fin (m' + 1)))), S.Nonempty →
      condSetDeficit S w = setDeficit S - rowDeficit S u := by
    intro S hS
    rw [condSetDeficit, ← sum_permMarg_mul_setDeficit_slice hS u]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (m' + 1))) _ _ fun v => ?_
    have hsl : permSlice S w v = S.filter fun a => a u = v 0 := by
      ext a; simp [mem_permSlice, w]
    simp [tupleMarg_apply, permMarg_apply, hsl]
  have hC : ∀ (S : Finset (Perm (Fin (m' + 1)))), S.Nonempty →
      condTotalCorr S w ≤ totalCorr S := by
    intro S hS
    refine le_trans ?_ (sum_permMarg_mul_totalCorr_slice_le hS u)
    apply le_of_eq
    rw [condTotalCorr]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (m' + 1))) _ _ fun v => ?_
    have hsl : permSlice S w v = S.filter fun a => a u = v 0 := by
      ext a; simp [mem_permSlice, w]
    have hfilt : (Finset.univ.filter fun x : Fin (m' + 1) => ∀ i : Fin 1, w i ≠ x) =
        Finset.univ.erase u := by
      ext x; simp [w, eq_comm]
    have hmarg : ∀ x : Fin (m' + 1), condSliceMarg S w v x =
        fun y => (((S.filter fun a => a u = v 0).filter fun a => a x = y).card : ℝ) /
          ((S.filter fun a => a u = v 0).card : ℝ) := by
      intro x; funext y; simp [condSliceMarg, hsl]
    rw [tupleMarg_apply, permMarg_apply, hsl, hfilt]
    simp_rw [hmarg]
    rfl
  refine ⟨A', B', hA', hB', hR', ?_⟩
  rw [hD A hA, hD B hB] at hpot
  have hCA := hC A hA
  have hCB := hC B hB
  simp_rw [rectDeficit_eq_add] at hpot ⊢
  nlinarith

/-- Average `condTotalCorr A w` over injective `w : Fin T → Fin m` drops by at least
`(m - T) * (avgCondEnt A 0 - avgCondEnt A T)`. -/
lemma avg_condTotalCorr_le {m T : ℕ} (hTm : T < m)
    {A : Finset (Perm (Fin m))} (hA : A.Nonempty) :
    (∑ w ∈ injTuples m T, condTotalCorr A w) / ((injTuples m T).card : ℝ) ≤
      totalCorr A - ((m - T : ℕ) : ℝ) * (avgCondEnt A 0 - avgCondEnt A T) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hpt : ∀ w ∈ injTuples m T,
      condTotalCorr A w ≤ totalCorr A -
        ∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
          (finEntropy (permMarg A x) -
            (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w))) := by
    intro w hw
    have hw_inj : Function.Injective w := mem_injTuples.mp hw
    have hchain := log_card_eq_finEntropy_add_cond hA
      (fun a : Perm (Fin m) => fun i : Fin T => a (w i))
    dsimp only at hchain
    have hfilt_eq : ∀ v : Fin T → Fin m,
        (A.filter fun a => (fun i : Fin T => a (w i)) = v) = permSlice A w v := by
      intro v; ext a; simp [mem_permSlice, funext_iff]
    simp_rw [hfilt_eq] at hchain
    have htm : (fun b => ((permSlice A w b).card : ℝ) / (A.card : ℝ)) = tupleMarg A w :=
      funext fun _ => (tupleMarg_apply A w _).symm
    rw [htm] at hchain
    simp_rw [← tupleMarg_apply] at hchain
    have hcond_x : ∀ x : Fin m,
        ∑ v : Fin T → Fin m, tupleMarg A w v * finEntropy (condSliceMarg A w v x) =
          finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w) := by
      intro x
      have hpair := finEntropy_push_pair hA
        (fun a : Perm (Fin m) => fun i : Fin T => a (w i))
        (fun a : Perm (Fin m) => a x)
      dsimp only at hpair
      simp_rw [hfilt_eq] at hpair
      rw [htm] at hpair
      simp_rw [← tupleMarg_apply] at hpair
      let eSnoc : ((Fin T → Fin m) × Fin m) ≃ (Fin (T + 1) → Fin m) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun v => (v ∘ Fin.castSucc, v (Fin.last T))
          left_inv := fun ⟨_, _⟩ => by
            refine Prod.ext (funext fun i => ?_) ?_
            · simp
            · simp
          right_inv := fun v => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
      have hp_eq : (fun p : (Fin T → Fin m) × Fin m =>
          ((A.filter fun a => (fun i : Fin T => a (w i)) = p.1 ∧ a x = p.2).card : ℝ) /
            (A.card : ℝ)) = tupleMarg A (Fin.snoc w x) ∘ eSnoc := by
        funext ⟨v, y⟩
        simp only [Function.comp_apply, tupleMarg_apply, eSnoc, Equiv.coe_fn_mk]
        have hcard : (A.filter fun a => (fun i : Fin T => a (w i)) = v ∧ a x = y).card =
            (permSlice A (Fin.snoc w x) (Fin.snoc v y)).card := by
          congr 1; ext a
          simp only [Finset.mem_filter, mem_permSlice, funext_iff]
          constructor
          · rintro ⟨ha, h1, h2⟩
            refine ⟨ha, fun i => ?_⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa using h2
            · simpa using h1 j
          · rintro ⟨ha, h⟩
            exact ⟨ha, fun j => by simpa using h j.castSucc, by simpa using h (Fin.last T)⟩
        rw [hcard]
      rw [hp_eq, finEntropy_comp_equiv eSnoc] at hpair
      change finEntropy (tupleMarg A (Fin.snoc w x)) =
        finEntropy (tupleMarg A w) +
          ∑ v, tupleMarg A w v * finEntropy (condSliceMarg A w v x) at hpair
      linarith
    have hsplit_c : condTotalCorr A w =
        (∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
          (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w))) -
        (Real.log (A.card : ℝ) - finEntropy (tupleMarg A w)) := by
      rw [condTotalCorr, Finset.sum_congr rfl fun v _ => mul_sub _ _ _, Finset.sum_sub_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => hcond_x x
      · linarith
    let W : Finset (Fin m) := Finset.univ.image w
    have hWc : Wᶜ = Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x) := by
      ext x; simp [W]
    have hsum_W : ∑ x ∈ W, finEntropy (permMarg A x) =
        ∑ i : Fin T, finEntropy (permMarg A (w i)) :=
      Finset.sum_image fun _ _ _ _ h => hw_inj h
    have htot_split : ∑ x : Fin m, finEntropy (permMarg A x) =
        (∑ i : Fin T, finEntropy (permMarg A (w i))) +
        ∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
          finEntropy (permMarg A x) := by
      rw [← hsum_W, ← hWc, Finset.sum_add_sum_compl]
    have hkl_nn := tupleKL_nonneg hA w
    rw [tupleKL_eq_sum_finEntropy_sub hA w] at hkl_nn
    rw [hsplit_c, totalCorr_eq_sub, htot_split]
    simp_rw [Finset.sum_sub_distrib]
    linarith
  have hsum_le : ∑ w ∈ injTuples m T, condTotalCorr A w ≤
      ((injTuples m T).card : ℝ) * totalCorr A -
      ∑ w ∈ injTuples m T, ∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
        (finEntropy (permMarg A x) -
          (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w))) := by
    calc ∑ w ∈ injTuples m T, condTotalCorr A w
        ≤ ∑ w ∈ injTuples m T, (totalCorr A -
            ∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
              (finEntropy (permMarg A x) -
                (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w)))) :=
          Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  -- Reindex the double sum over `(w, x)` into `u ∈ injTuples m (T + 1)` via `Fin.snoc w x`
  have hdouble : ∑ w ∈ injTuples m T,
        ∑ x ∈ Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x),
          (finEntropy (permMarg A x) -
            (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w))) =
      ∑ u ∈ injTuples m (T + 1),
        (finEntropy (permMarg A (u (Fin.last T))) -
          (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc)))) := by
    have hsig := Finset.sum_sigma' (injTuples m T)
      (fun w => Finset.univ.filter (fun x : Fin m => ∀ i : Fin T, w i ≠ x))
      (fun w x => finEntropy (permMarg A x) -
        (finEntropy (tupleMarg A (Fin.snoc w x)) - finEntropy (tupleMarg A w)))
    rw [hsig]
    refine Finset.sum_bij (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨w, x⟩ hp
      rw [Finset.mem_sigma] at hp
      have hw_inj : Function.Injective w := mem_injTuples.mp hp.1
      have hwx : ∀ i : Fin T, w i ≠ x := (Finset.mem_filter.mp hp.2).2
      refine mem_injTuples.mpr fun i j => ?_
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
        intro hij
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hwx j' hij.symm).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact (hwx i' hij).elim
      · simp only [Fin.snoc_castSucc] at hij
        rw [hw_inj hij]
    · rintro ⟨w₁, x₁⟩ _ ⟨w₂, x₂⟩ _ h
      have hx : x₁ = x₂ := by
        have := congrFun h (Fin.last T); simpa using this
      have hw : w₁ = w₂ := funext fun i => by
        have := congrFun h i.castSucc; simpa using this
      subst hx; subst hw; rfl
    · intro u hu
      have hu_inj : Function.Injective u := mem_injTuples.mp hu
      refine ⟨⟨u ∘ Fin.castSucc, u (Fin.last T)⟩, Finset.mem_sigma.mpr
        ⟨mem_injTuples.mpr (hu_inj.comp (Fin.castSucc_injective T)),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i h =>
           Fin.castSucc_ne_last i (hu_inj h)⟩⟩, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    · rintro ⟨w, x⟩ _
      have hcomp : (Fin.snoc w x : Fin (T + 1) → Fin m) ∘ Fin.castSucc = w :=
        funext fun i => by simp
      simp [hcomp]
  -- Evaluate the first term `∑ u ∈ injTuples m (T + 1), finEntropy (permMarg A (u (Fin.last T)))`
  have hfirst : ∑ u ∈ injTuples m (T + 1), finEntropy (permMarg A (u (Fin.last T))) =
      ((injTuples m (T + 1)).card : ℝ) * avgCondEnt A 0 := by
    rw [avgCondEnt_zero hm1 hA]
    have hfib : ∑ u ∈ injTuples m (T + 1), finEntropy (permMarg A (u (Fin.last T))) =
        ∑ x : Fin m, (((injTuples m (T + 1)).filter fun u => u (Fin.last T) = x).card : ℝ) *
          finEntropy (permMarg A x) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin (T + 1) → Fin m => u (Fin.last T))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcon : ∑ u ∈ (injTuples m (T + 1)).filter (fun u => u (Fin.last T) = x),
          finEntropy (permMarg A (u (Fin.last T))) =
          ∑ _u ∈ (injTuples m (T + 1)).filter (fun u => u (Fin.last T) = x),
            finEntropy (permMarg A x) :=
        Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hcard_x : ∀ x : Fin m,
        (((injTuples m (T + 1)).filter fun u => u (Fin.last T) = x).card : ℝ) =
          ((injTuples m (T + 1)).card : ℝ) / (m : ℝ) := by
      intro x
      have heq_all : ∀ y : Fin m,
          ((injTuples m (T + 1)).filter fun u => u (Fin.last T) = y).card =
          ((injTuples m (T + 1)).filter fun u => u (Fin.last T) = x).card := by
        intro y
        refine Finset.card_bij (fun u _ => Equiv.swap y x ∘ u) ?_ ?_ ?_
        · intro u hu
          have hu1 := (Finset.mem_filter.mp hu).1
          have hu2 := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr
            ⟨mem_injTuples.mpr ((Equiv.swap y x).injective.comp (mem_injTuples.mp hu1)),
             by simp [hu2]⟩
        · intro u₁ _ u₂ _ h; funext k; exact (Equiv.swap y x).injective (congrFun h k)
        · intro u hu
          have hu1 := (Finset.mem_filter.mp hu).1
          have hu2 := (Finset.mem_filter.mp hu).2
          refine ⟨Equiv.swap y x ∘ u, Finset.mem_filter.mpr
            ⟨mem_injTuples.mpr ((Equiv.swap y x).injective.comp (mem_injTuples.mp hu1)),
             by simp [hu2]⟩, funext fun k => by simp⟩
      have htot : ∑ y : Fin m, ((injTuples m (T + 1)).filter fun u => u (Fin.last T) = y).card =
          (injTuples m (T + 1)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (s := injTuples m (T + 1)) (t := Finset.univ)
          (f := fun u : Fin (T + 1) → Fin m => u (Fin.last T))
          (fun _ _ => Finset.mem_univ _)).symm
      simp_rw [heq_all] at htot
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hcast : (m : ℝ) * (((injTuples m (T + 1)).filter fun u =>
          u (Fin.last T) = x).card : ℝ) = ((injTuples m (T + 1)).card : ℝ) := by exact_mod_cast htot
      exact eq_div_of_mul_eq hm_pos.ne' (by linarith)
    rw [hfib]
    simp_rw [hcard_x]
    rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]
  have hsecond : ∑ u ∈ injTuples m (T + 1),
        (finEntropy (tupleMarg A u) - finEntropy (tupleMarg A (u ∘ Fin.castSucc))) =
      ((injTuples m (T + 1)).card : ℝ) * avgCondEnt A T := by
    have hpos : (0 : ℝ) < ((injTuples m (T + 1)).card : ℝ) :=
      Nat.cast_pos.mpr (card_injTuples_pos (by omega))
    rw [avgCondEnt_eq_div, mul_div_cancel₀ _ hpos.ne']
  rw [hdouble, Finset.sum_sub_distrib, hfirst, hsecond] at hsum_le
  have hcard_rel : ((injTuples m (T + 1)).card : ℝ) =
      ((m - T : ℕ) : ℝ) * ((injTuples m T).card : ℝ) := by
    have hnat : (injTuples m (T + 1)).card = (m - T) * (injTuples m T).card := by
      rw [card_injTuples, card_injTuples, Nat.descFactorial_succ]
    exact_mod_cast hnat
  have hcT_pos : (0 : ℝ) < ((injTuples m T).card : ℝ) :=
    Nat.cast_pos.mpr (card_injTuples_pos (by omega))
  rw [div_le_iff₀ hcT_pos]
  rw [hcard_rel] at hsum_le
  linarith

/-- Averaged `T`-step contraction: there exists a nonempty contracted 1-rectangle `(A', B')` on
`Fin (m - T)` whose weighted potential drops by at least
`c₂ * (m - T) * ((avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T))`. -/
theorem exists_T_step_contraction {m T : ℕ} (hTm : T < m)
    {A B : Finset (Perm (Fin m))} (hA : A.Nonempty) (hB : B.Nonempty)
    (hR : IsSymMatchingRect A B)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ A' B' : Finset (Perm (Fin (m - T))),
      A'.Nonempty ∧ B'.Nonempty ∧ IsSymMatchingRect A' B' ∧
      c₁ * rectDeficit A' B' + c₂ * (totalCorr A' + totalCorr B') ≤
        c₁ * rectDeficit A B +
        c₂ * (totalCorr A + totalCorr B -
          ((m - T : ℕ) : ℝ) *
            ((avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T))) := by
  have hne : (injTuples m T).Nonempty := Finset.card_pos.mp (card_injTuples_pos (by omega))
  have hcT_pos : (0 : ℝ) < ((injTuples m T).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  let f (w : Fin T → Fin m) : ℝ :=
    c₁ * (condSetDeficit A w + condSetDeficit B w) +
    c₂ * (condTotalCorr A w + condTotalCorr B w)
  -- Pick `w ∈ injTuples m T` with `f w ≤ average`
  have hex_w : ∃ w ∈ injTuples m T,
      f w ≤ (∑ w' ∈ injTuples m T, f w') / ((injTuples m T).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ w ∈ injTuples m T,
        (∑ w' ∈ injTuples m T, f w') / ((injTuples m T).card : ℝ) <
        ∑ w ∈ injTuples m T, f w :=
      Finset.sum_lt_sum_of_nonempty hne hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcT_pos.ne'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w, hw, hfw⟩ := hex_w
  have hw_inj : Function.Injective w := mem_injTuples.mp hw
  obtain ⟨A', B', hA', hB', hR', hpot⟩ :=
    exists_multi_step_contraction T hTm hA hB hR w hw_inj hc₁ hc₂
  have havg_D : (∑ w' ∈ injTuples m T, (condSetDeficit A w' + condSetDeficit B w')) /
      ((injTuples m T).card : ℝ) ≤ rectDeficit A B := by
    rw [div_le_iff₀ hcT_pos, rectDeficit_eq_add]
    calc ∑ w' ∈ injTuples m T, (condSetDeficit A w' + condSetDeficit B w')
        ≤ ∑ _w' ∈ injTuples m T, (setDeficit A + setDeficit B) := by
          refine Finset.sum_le_sum fun w' hw' => add_le_add
            (condSetDeficit_le_setDeficit (by omega) hA (mem_injTuples.mp hw'))
            (condSetDeficit_le_setDeficit (by omega) hB (mem_injTuples.mp hw'))
      _ = ((injTuples m T).card : ℝ) * (setDeficit A + setDeficit B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (setDeficit A + setDeficit B) * ((injTuples m T).card : ℝ) := mul_comm _ _
  have havg_CA := avg_condTotalCorr_le hTm hA
  have havg_CB := avg_condTotalCorr_le hTm hB
  have havg_f : (∑ w' ∈ injTuples m T, f w') / ((injTuples m T).card : ℝ) =
      c₁ * ((∑ w' ∈ injTuples m T, (condSetDeficit A w' + condSetDeficit B w')) /
        ((injTuples m T).card : ℝ)) +
      c₂ * ((∑ w' ∈ injTuples m T, condTotalCorr A w') / ((injTuples m T).card : ℝ) +
        (∑ w' ∈ injTuples m T, condTotalCorr B w') / ((injTuples m T).card : ℝ)) := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  refine ⟨A', B', hA', hB', hR', ?_⟩
  have hle : f w ≤ c₁ * rectDeficit A B +
      c₂ * (totalCorr A + totalCorr B -
        ((m - T : ℕ) : ℝ) *
          ((avgCondEnt A 0 - avgCondEnt A T) + (avgCondEnt B 0 - avgCondEnt B T))) := by
    rw [havg_f] at hfw
    nlinarith
  exact hpot.trans hle

end Papers.arxiv_2512_23121
