module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
public import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2507_06896.Balance
import Papers.arxiv_2507_06896.Expansivity

/-!
# Binary Non-Vacuity Witnesses for Expansivity and Sensitivity of 1D NUCA

This module provides concrete binary witnesses supporting Section 6 ("Expansivity") of
`samplepaper.tex` (`arXiv:2507.06896`) strictly under standard
Lean axioms:

* `Papers.arxiv_2507_06896.leftShift_isExpansive_witness`: non-vacuity check exhibiting a
  nontrivial bijective, balanced, expansive, and sensitive radius-`1` NUCA over `Fin 2`.
* `Papers.arxiv_2507_06896.xor_isPositivelyExpansive_witness`: non-vacuity check exhibiting a
  positively expansive and sensitive radius-`1` NUCA (the uniform binary XOR rule) over `ZMod 2`.
* `Papers.arxiv_2507_06896.xor_not_strictlyPositivelyExpansive`: disproof showing that the
  uniform binary XOR rule fails the literal `0 < n` variant of Definition 17
  (`samplepaper.tex:643`).
* `Papers.arxiv_2507_06896.not_strictlyPositivelyExpansive_of_finite_nontrivial`: general disproof
  showing that over any finite nontrivial state set `S`, no 1D NUCA satisfies the literal `0 < n`
  variant of Definition 17 (`samplepaper.tex:643`).

## Source correspondence

Supports Section 6 of `samplepaper.tex` (`arXiv:2507.06896`).
-/

public section

namespace Papers.arxiv_2507_06896

/-- Non-vacuity witness: the uniform binary left shift is a bijective, balanced, expansive, and
sensitive radius-`1` NUCA over `Fin 2`. -/
theorem leftShift_isExpansive_witness :
    let rule : GradedLocalRule (Fin 2) := { radius := 1, rule := fun w ↦ w 2 }
    let θ : ℤ → GradedLocalRule (Fin 2) := fun _ ↦ rule
    let ℛ : RuleSet (Fin 2) := {rule}
    (∀ x : ℤ, θ x ∈ ℛ) ∧
      Function.Bijective (globalTransition θ) ∧
      IsBalanced θ ∧
      IsExpansive θ ∧
      IsSensitive θ := by
  intro rule θ ℛ
  have hmem : ∀ x : ℤ, θ x ∈ ℛ := fun _ ↦ Finset.mem_singleton_self _
  have hglob : globalTransition θ = leftShift := by
    funext c x
    simp only [θ, rule, globalTransition_apply, Dynamics.twoSidedWindow_apply, Fin.val_two,
      leftShift_apply]
    exact congrArg c (by omega)
  have hbij : Function.Bijective (globalTransition θ) := by
    rw [hglob]
    refine ⟨fun c₁ c₂ h ↦ funext fun x ↦ ?_, fun c ↦ ⟨rightShift c, funext fun x ↦ ?_⟩⟩
    · have h1 := congrFun h (x - 1)
      simp only [leftShift_apply] at h1
      rwa [show x - 1 + 1 = x by omega] at h1
    · simp only [leftShift_apply, rightShift_apply]
      exact congrArg c (by omega)
  have hbal : IsBalanced θ := bij_bal ℛ θ hmem hbij
  have hexp : IsExpansive θ := by
    refine ⟨hbij, {0}, fun c e hce ↦ ?_⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hce
    refine ⟨n, fun hmem_cyl ↦ ?_⟩
    have hpow : ∀ (k : ℤ) (u : ℤ → Fin 2) (x : ℤ),
        (Equiv.ofBijective (globalTransition θ) hbij ^ k) u x = u (x + k) := by
      intro k u x
      cases k with
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        clear hmem_cyl hce hn
        induction m generalizing u x with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, ih]
          change globalTransition θ u (x + (m : ℤ)) = u (x + ((m + 1 : ℕ) : ℤ))
          rw [hglob, leftShift_apply]
          exact congrArg u (by omega)
      | negSucc m =>
        have hinv : ∀ v : ℤ → Fin 2,
            (Equiv.ofBijective (globalTransition θ) hbij)⁻¹ v = rightShift v := by
          intro v
          apply hbij.1
          have hl : globalTransition θ ((Equiv.ofBijective (globalTransition θ) hbij)⁻¹ v) = v :=
            (Equiv.ofBijective (globalTransition θ) hbij).apply_symm_apply v
          rw [hl, hglob]
          funext z
          simp only [leftShift_apply, rightShift_apply]
          exact congrArg v (by omega)
        have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
        rw [hneg, zpow_neg, zpow_natCast, ← inv_pow]
        clear hmem_cyl hce hn
        have hpow_inv : ∀ (k : ℕ) (v : ℤ → Fin 2) (y : ℤ),
            ((Equiv.ofBijective (globalTransition θ) hbij)⁻¹ ^ k) v y = v (y - k) := by
          intro k v y
          induction k generalizing v y with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Equiv.Perm.mul_apply, ih, hinv, rightShift_apply]
            exact congrArg v (by omega)
        rw [hpow_inv]
        exact congrArg u (by omega)
    have h0 := hmem_cyl 0 (Finset.mem_singleton_self 0)
    rw [hpow, hpow, zero_add] at h0
    exact hn h0.symm
  exact ⟨hmem, hbij, hbal, hexp, isSensitive_of_isExpansive ℛ θ hmem hexp⟩

/-- Non-vacuity witness: the uniform binary XOR rule `f(a, b, c) = a + c` over `ZMod 2` is
a positively expansive and sensitive radius-`1` NUCA on observation window `{0, 1}`. -/
theorem xor_isPositivelyExpansive_witness :
    let rule : GradedLocalRule (ZMod 2) := { radius := 1, rule := fun w ↦ w 0 + w 2 }
    let θ : ℤ → GradedLocalRule (ZMod 2) := fun _ ↦ rule
    let ℛ : RuleSet (ZMod 2) := {rule}
    (∀ x : ℤ, θ x ∈ ℛ) ∧
      IsPositivelyExpansive θ ∧
      IsSensitive θ := by
  intro rule θ ℛ
  have hmem : ∀ x : ℤ, θ x ∈ ℛ := fun _ ↦ Finset.mem_singleton_self _
  have hH_apply : ∀ (u : ℤ → ZMod 2) (z : ℤ),
      globalTransition θ u z = u (z - 1) + u (z + 1) := by
    intro u z
    simp only [θ, rule, globalTransition_apply, Dynamics.twoSidedWindow_apply, Fin.val_zero,
      Fin.val_two]
    have h0 : z - ((1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = z - 1 := by omega
    have h2 : z - ((1 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = z + 1 := by omega
    rw [h0, h2]
  have hH_sub : ∀ (u v : ℤ → ZMod 2) (z : ℤ),
      globalTransition θ (fun y ↦ u y - v y) z =
        globalTransition θ u z - globalTransition θ v z := by
    intro u v z
    rw [hH_apply, hH_apply, hH_apply]
    ring
  have hH_iter_sub : ∀ (n : ℕ) (u v : ℤ → ZMod 2) (z : ℤ),
      (globalTransition θ)^[n] (fun y ↦ u y - v y) z =
        (globalTransition θ)^[n] u z - (globalTransition θ)^[n] v z := by
    intro n u v
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfn : (globalTransition θ)^[n] (fun y ↦ u y - v y) =
          fun y ↦ (globalTransition θ)^[n] u y - (globalTransition θ)^[n] v y := funext ih
      rw [hfn, hH_sub]
  have hpos : IsPositivelyExpansive θ := by
    refine ⟨{0, 1}, fun c e hce ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hce
    by_contra! hall
    let d : ℤ → ZMod 2 := fun y ↦ c y - e y
    have hd_obs : ∀ n : ℕ,
        (globalTransition θ)^[n] d 0 = 0 ∧ (globalTransition θ)^[n] d 1 = 0 := by
      intro n
      have hmem_cyl := hall n
      have h0 : (globalTransition θ)^[n] e 0 = (globalTransition θ)^[n] c 0 :=
        hmem_cyl 0 (by simp)
      have h1 : (globalTransition θ)^[n] e 1 = (globalTransition θ)^[n] c 1 :=
        hmem_cyl 1 (by simp)
      refine ⟨?_, ?_⟩
      · rw [hH_iter_sub, h0, sub_self]
      · rw [hH_iter_sub, h1, sub_self]
    have hvanish : ∀ k : ℕ, ∀ x : ℤ, -(k : ℤ) ≤ x → x ≤ (k : ℤ) + 1 → d x = 0 := by
      intro k
      induction k with
      | zero =>
        intro x hxlo hxhi
        have hx01 : x = 0 ∨ x = 1 := by omega
        rcases hx01 with rfl | rfl
        · exact (hd_obs 0).1
        · exact (hd_obs 0).2
      | succ k ih =>
        have hstep : ∀ m : ℕ, m ≤ k + 1 →
            (∀ z : ℤ, -(k : ℤ) + (m : ℤ) ≤ z → z ≤ (k : ℤ) + 1 - (m : ℤ) →
              (globalTransition θ)^[m] d z = 0) ∧
            (globalTransition θ)^[m] d (-(k : ℤ) - 1 + (m : ℤ)) = d (-(k : ℤ) - 1) ∧
            (globalTransition θ)^[m] d ((k : ℤ) + 2 - (m : ℤ)) = d ((k : ℤ) + 2) := by
          intro m hm
          induction m with
          | zero =>
            refine ⟨fun z hzlo hzhi ↦ ih z (by omega) (by omega), ?_, ?_⟩
            · exact congrArg d (by omega)
            · exact congrArg d (by omega)
          | succ m ihm =>
            obtain ⟨ih_mid, ih_left, ih_right⟩ := ihm (Nat.le_of_succ_le hm)
            refine ⟨fun z hzlo hzhi ↦ ?_, ?_, ?_⟩
            · rw [Function.iterate_succ_apply', hH_apply]
              rw [ih_mid (z - 1) (by omega) (by omega), ih_mid (z + 1) (by omega) (by omega),
                add_zero]
            · rw [Function.iterate_succ_apply', hH_apply]
              have hl : -(k : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) - 1 = -(k : ℤ) - 1 + (m : ℤ) := by
                omega
              have hr : -(k : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) + 1 + (m : ℤ) := by
                omega
              rw [hl, hr, ih_left, ih_mid (-(k : ℤ) + 1 + (m : ℤ)) (by omega) (by omega), add_zero]
            · rw [Function.iterate_succ_apply', hH_apply]
              have hl : (k : ℤ) + 2 - ((m + 1 : ℕ) : ℤ) - 1 = (k : ℤ) - (m : ℤ) := by omega
              have hr : (k : ℤ) + 2 - ((m + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 - (m : ℤ) := by
                omega
              rw [hl, hr, ih_mid ((k : ℤ) - (m : ℤ)) (by omega) (by omega), ih_right, zero_add]
        obtain ⟨_, hL, hR⟩ := hstep (k + 1) (le_refl _)
        have hL0 : -(k : ℤ) - 1 + ((k + 1 : ℕ) : ℤ) = 0 := by omega
        have hR1 : (k : ℤ) + 2 - ((k + 1 : ℕ) : ℤ) = 1 := by omega
        rw [hL0] at hL
        rw [hR1] at hR
        have hneg : d (-(k : ℤ) - 1) = 0 := hL.symm.trans (hd_obs (k + 1)).1
        have hpos1 : d ((k : ℤ) + 2) = 0 := hR.symm.trans (hd_obs (k + 1)).2
        intro x hxlo hxhi
        by_cases hxL : x = -(k : ℤ) - 1
        · rw [hxL]; exact hneg
        · by_cases hxR : x = (k : ℤ) + 2
          · rw [hxR]; exact hpos1
          · exact ih x (by omega) (by omega)
    have hx₀_zero : d x₀ = 0 :=
      hvanish x₀.natAbs x₀ (by omega) (by omega)
    exact hx₀ (sub_eq_zero.mp hx₀_zero)
  exact ⟨hmem, hpos, isSensitive_of_isPositivelyExpansive hpos⟩

/-- Disproof for `Definition 17` (`samplepaper.tex:643`, `arXiv:2507.06896`): under the literal
`0 < n` condition, the uniform binary XOR rule `f(a, b, c) = a + c` over `ZMod 2` fails
positive expansivity because `0^∞ ≠ 1^∞` yet both map to `0^∞` in one step. -/
theorem xor_not_strictlyPositivelyExpansive :
    let rule : GradedLocalRule (ZMod 2) := { radius := 1, rule := fun w ↦ w 0 + w 2 }
    let θ : ℤ → GradedLocalRule (ZMod 2) := fun _ ↦ rule
    ¬ ∃ E : Finset ℤ, ∀ c e : ℤ → ZMod 2, c ≠ e →
        ∃ n : ℕ, 0 < n ∧ (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E := by
  intro rule θ ⟨E, hE⟩
  have hne : (fun _ : ℤ ↦ (0 : ZMod 2)) ≠ fun _ : ℤ ↦ (1 : ZMod 2) := by
    intro heq
    have h0 : (0 : ZMod 2) = 1 := congrFun heq 0
    exact zero_ne_one h0
  obtain ⟨n, hn_pos, hn_not⟩ := hE (fun _ ↦ 0) (fun _ ↦ 1) hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  have hstep :
      globalTransition θ (fun _ ↦ 1) = globalTransition θ (fun _ ↦ 0) := by
    funext x
    simp only [θ, rule, globalTransition_apply, Dynamics.twoSidedWindow_apply]
    decide
  have hiter :
      (globalTransition θ)^[m + 1] (fun _ ↦ 1) = (globalTransition θ)^[m + 1] (fun _ ↦ 0) := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
  apply hn_not
  rw [mem_cylinder_iff]
  intro x _
  exact congrFun hiter x

/-- General disproof for `Definition 17` (`samplepaper.tex:643`, `arXiv:2507.06896`): over any
finite nontrivial state set `S`, no 1D NUCA `θ` satisfies the literal `0 < n` variant of positive
expansivity. -/
theorem not_strictlyPositivelyExpansive_of_finite_nontrivial
    {S : Type*} [Finite S] [Nontrivial S] (θ : ℤ → GradedLocalRule S) :
    ¬ ∃ E : Finset ℤ, ∀ c e : ℤ → S, c ≠ e →
        ∃ n : ℕ, 0 < n ∧ (globalTransition θ)^[n] e ∉ cylinder ((globalTransition θ)^[n] c) E := by
  rintro ⟨E, hE⟩
  let : Fintype S := Fintype.ofFinite S
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let Φ : (ℤ → S) → (ℕ → (↥E → S)) := fun c m x ↦ (globalTransition θ)^[m + 1] c x.1
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun m ↦ continuous_pi fun x ↦ ?_
    exact (continuous_apply x.1).comp ((continuous_globalTransition θ).iterate (m + 1))
  have hΦ_inj : Function.Injective Φ := by
    intro c e hce
    by_contra hne
    obtain ⟨n, hn_pos, hn_not⟩ := hE c e hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    apply hn_not
    rw [mem_cylinder_iff]
    intro x hx
    exact (congrFun (congrFun hce m) ⟨x, hx⟩).symm
  have hH_inj : Function.Injective (globalTransition θ) := by
    intro c e hce
    by_contra hne
    obtain ⟨n, hn_pos, hn_not⟩ := hE c e hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    have hiter : (globalTransition θ)^[m + 1] e = (globalTransition θ)^[m + 1] c := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hce]
    apply hn_not
    rw [mem_cylinder_iff]
    intro x _
    exact congrFun hiter x
  let Y : Set (ℕ → (↥E → S)) := Set.range Φ
  have hY_compact : IsCompact Y := isCompact_range hΦ_cont
  let σ : (ℕ → (↥E → S)) → (ℕ → (↥E → S)) := fun u m ↦ u (m + 1)
  have hσ_mem : ∀ {u}, u ∈ Y → σ u ∈ Y := by
    rintro u ⟨c, rfl⟩
    refine ⟨globalTransition θ c, ?_⟩
    funext m x
    simp only [σ, Φ, Function.iterate_succ_apply]
  have hσ_inj : ∀ {u v}, u ∈ Y → v ∈ Y → σ u = σ v → u = v := by
    rintro u v ⟨c, rfl⟩ ⟨e, rfl⟩ huv
    have h1 : Φ (globalTransition θ c) = Φ (globalTransition θ e) := by
      funext m x
      have hmx := congrFun (congrFun huv m) x
      simpa only [σ, Φ, Function.iterate_succ_apply] using hmx
    exact congrArg Φ (hH_inj (hΦ_inj h1))
  let K : Set ((ℕ → (↥E → S)) × (ℕ → (↥E → S))) :=
    (Y ×ˢ Y) ∩ {p | p.1 0 ≠ p.2 0}
  have hK_closed : IsClosed {p : (ℕ → (↥E → S)) × (ℕ → (↥E → S)) | p.1 0 ≠ p.2 0} := by
    have hcont : Continuous (fun p : (ℕ → (↥E → S)) × (ℕ → (↥E → S)) ↦ (p.1 0, p.2 0)) :=
      ((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 0).comp continuous_snd)
    exact (isClosed_discrete {q : (↥E → S) × (↥E → S) | q.1 ≠ q.2}).preimage hcont
  have hK_compact : IsCompact K := (hY_compact.prod hY_compact).inter_right hK_closed
  let U : ℕ → Set ((ℕ → (↥E → S)) × (ℕ → (↥E → S))) :=
    fun M ↦ {p | ∃ i < M, p.1 (i + 1) ≠ p.2 (i + 1)}
  have hU_open : ∀ M, IsOpen (U M) := by
    intro M
    have hset : U M = ⋃ i : Fin M, {p | p.1 (i.1 + 1) ≠ p.2 (i.1 + 1)} := by
      ext p
      simp [U, Fin.exists_iff]
    rw [hset]
    refine isOpen_iUnion fun i ↦ ?_
    have hcont :
        Continuous (fun p : (ℕ → (↥E → S)) × (ℕ → (↥E → S)) ↦ (p.1 (i.1 + 1), p.2 (i.1 + 1))) :=
      ((continuous_apply (i.1 + 1)).comp continuous_fst).prodMk
        ((continuous_apply (i.1 + 1)).comp continuous_snd)
    exact (isOpen_discrete {q : (↥E → S) × (↥E → S) | q.1 ≠ q.2}).preimage hcont
  have hK_cov : K ⊆ ⋃ M, U M := by
    intro p ⟨⟨hp1, hp2⟩, hne0⟩
    by_contra hnot
    have heq_shift : σ p.1 = σ p.2 := by
      funext i
      by_contra hne_i
      exact hnot (Set.mem_iUnion.mpr ⟨i + 1, i, Nat.lt_succ_self i, hne_i⟩)
    exact hne0 (congrFun (hσ_inj hp1 hp2 heq_shift) 0)
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover U hU_open hK_cov
  let M₀ : ℕ := s.sup id
  have hwindow0 : ∀ u ∈ Y, ∀ v ∈ Y,
      (∀ i < M₀, u (i + 1) = v (i + 1)) → u 0 = v 0 := by
    intro u hu v hv hall
    by_contra hne0
    have hmemU : (u, v) ∈ ⋃ M ∈ s, U M := hs ⟨⟨hu, hv⟩, hne0⟩
    rcases Set.mem_iUnion₂.mp hmemU with ⟨M, hMs, i, hiM, hne_i⟩
    have hiM0 : i < M₀ := lt_of_lt_of_le hiM (Finset.le_sup (f := id) hMs)
    exact hne_i (hall i hiM0)
  have hσ_iter : ∀ k : ℕ, ∀ u, u ∈ Y → σ^[k] u ∈ Y := by
    intro k
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact hσ_mem (ih u hu)
  have hσ_iter_apply : ∀ k : ℕ, ∀ u m, σ^[k] u m = u (m + k) := by
    intro k
    induction k with
    | zero => intro u m; rfl
    | succ k ih =>
      intro u m
      rw [Function.iterate_succ_apply']
      simp only [σ]
      rw [ih]
      exact congrArg u (by omega)
  have hstep : ∀ k u v, u ∈ Y → v ∈ Y →
      (∀ i < M₀, u (i + 1 + k) = v (i + 1 + k)) → u k = v k := by
    intro k u v hu hv hall
    have h0 := hwindow0 (σ^[k] u) (hσ_iter k u hu) (σ^[k] v) (hσ_iter k v hv) fun i hi ↦ by
      rw [hσ_iter_apply, hσ_iter_apply]
      exact hall i hi
    simpa only [hσ_iter_apply, zero_add] using h0
  have hback : ∀ N d : ℕ, ∀ u ∈ Y, ∀ v ∈ Y,
      (∀ i < M₀, u (N + 1 + i) = v (N + 1 + i)) →
      ∀ t ≤ d, t ≤ N → u (N - t) = v (N - t) := by
    intro N d
    induction d with
    | zero =>
      intro u hu v hv hall t htd htN
      obtain rfl : t = 0 := Nat.le_zero.mp htd
      refine hstep N u v hu hv fun i hi ↦ ?_
      have hrew : i + 1 + N = N + 1 + i := by omega
      rw [hrew]
      exact hall i hi
    | succ d ih =>
      intro u hu v hv hall t htd htN
      rcases Nat.lt_or_eq_of_le htd with ht_lt | rfl
      · exact ih u hu v hv hall t (Nat.lt_succ_iff.mp ht_lt) htN
      · refine hstep (N - (d + 1)) u v hu hv fun i hi ↦ ?_
        by_cases hle : i + 1 + (N - (d + 1)) ≤ N
        · have ht' : N - (i + 1 + (N - (d + 1))) ≤ d := by omega
          have htN' : N - (i + 1 + (N - (d + 1))) ≤ N := by omega
          have hrew : N - (N - (i + 1 + (N - (d + 1)))) = i + 1 + (N - (d + 1)) := by omega
          rw [← hrew]
          exact ih u hu v hv hall _ ht' htN'
        · have hi' : i + 1 + (N - (d + 1)) - (N + 1) < M₀ := by omega
          have hrew : N + 1 + (i + 1 + (N - (d + 1)) - (N + 1)) = i + 1 + (N - (d + 1)) := by
            omega
          rw [← hrew]
          exact hall _ hi'
  let K_card : ℕ := Fintype.card (Fin M₀ → (↥E → S)) + 1
  obtain ⟨s₀, s₁, hs⟩ := exists_pair_ne S
  let g : Fin K_card → (ℤ → S) := fun a x ↦ if x = (a.1 : ℤ) then s₁ else s₀
  have hg_inj : Function.Injective (fun a ↦ Φ (g a)) := by
    intro a b hab
    apply Fin.ext
    have hg_eq : g a = g b := hΦ_inj hab
    have hval := congrFun hg_eq (a.1 : ℤ)
    by_contra hne
    have hne_z : (a.1 : ℤ) ≠ (b.1 : ℤ) := by omega
    simp only [g, ↓reduceIte, hne_z] at hval
    exact hs hval.symm
  classical
  let idx : Fin K_card × Fin K_card → ℕ := fun p ↦
    if h : p.1 ≠ p.2 then Nat.find (Function.ne_iff.mp fun heq ↦ h (hg_inj heq)) else 0
  let N : ℕ := Finset.univ.sup idx
  let w : Fin K_card → (Fin M₀ → (↥E → S)) := fun a i ↦ Φ (g a) (N + 1 + i.1)
  have hcard : Fintype.card (Fin M₀ → (↥E → S)) < Fintype.card (Fin K_card) := by
    simp [K_card]
  obtain ⟨a, b, hab, hw⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
  have hidx_le : idx (a, b) ≤ N := Finset.le_sup (Finset.mem_univ (a, b))
  have hidx_ne : Φ (g a) (idx (a, b)) ≠ Φ (g b) (idx (a, b)) := by
    dsimp only [idx]
    split_ifs
    exact Nat.find_spec (Function.ne_iff.mp fun heq ↦ hab (hg_inj heq))
  have hall : ∀ i < M₀, Φ (g a) (N + 1 + i) = Φ (g b) (N + 1 + i) :=
    fun i hi ↦ congrFun hw ⟨i, hi⟩
  have hagree :=
    hback N N (Φ (g a)) ⟨g a, rfl⟩ (Φ (g b)) ⟨g b, rfl⟩ hall (N - idx (a, b)) (Nat.sub_le _ _)
      (Nat.sub_le _ _)
  have hrew : N - (N - idx (a, b)) = idx (a, b) := Nat.sub_sub_self hidx_le
  rw [hrew] at hagree
  exact hidx_ne hagree

end Papers.arxiv_2507_06896
