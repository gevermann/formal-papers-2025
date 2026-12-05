module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.ConformalEigenmeasure
public import Papers.arxiv_2501_10932.MaxEntropyAubry

/-!
# Key Exponential-Scale Inequality (`arXiv:2501.10932`)

Formalizes Section 3.2 of Leplaideur (`arXiv:2501.10932`, lines 872–1092):
- `sftNbhdTransferOp`: continuous neighborhood transfer operator coinciding with `nbhdTransferOp`
  on `maxInvNbhd T C ε`.
- `exists_limitMeasure_ineq`: Equations `equja1-nono`, `equja2-nono`, and `equja3-nono` for
  arbitrary `(N₁, ε₁)` against a weak* accumulation point $\nu_{1/\infty}$ supported on $\Omega_i$.
- `exists_escape_preimage_bound`: Claim `claimbypro` (lines 1051–1054).
- `calibratedSubaction_ineq_of_pressure_le` and `prop_minoprincipale`: Proposition
  `prop-minoprincipale` ($\gamma + V(\Omega_i) \ge S^{\mathrm{ext}}(j, i) + V(\Omega_j)$) for
  both $j \ne i$ and $j = i$ via the Borel escape-neighborhood decomposition
  $\Omega'_{i, k, \varepsilon_1}$.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section NbhdTransferExtension

variable {ι : Type*}

private lemma isClopen_sftPrefix' [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (n : ℕ) (w : Fin n → ι) :
    IsClopen {z : Dynamics.OneSidedMarkovSpace T | Dynamics.IsOneSidedPrefix T n z w} := by
  cases n with
  | zero =>
    rw [show {z : Dynamics.OneSidedMarkovSpace T | Dynamics.IsOneSidedPrefix T 0 z w} =
      Set.univ by ext z; simp [Dynamics.isOneSidedPrefix_iff]]
    exact isClopen_univ
  | succ m =>
    by_cases hw : ∀ j : Fin m, T (w j.castSucc) (w j.succ)
    · rw [show {z : Dynamics.OneSidedMarkovSpace T |
          Dynamics.IsOneSidedPrefix T (m + 1) z w} =
          {z : Dynamics.OneSidedMarkovSpace T | T (w (Fin.last m)) (z.1 0)} by
        ext z
        simp only [Set.mem_ofPred_eq, Dynamics.isOneSidedPrefix_iff, Nat.add_sub_cancel,
          Nat.succ_pos, forall_true_left]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ hw ⟨i, Nat.lt_of_succ_lt_succ hi⟩, h⟩⟩]
      exact isClopen_sftCoordPred T (T (w (Fin.last m)))
    · have hemp :
          {z : Dynamics.OneSidedMarkovSpace T | Dynamics.IsOneSidedPrefix T (m + 1) z w} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Dynamics.isOneSidedPrefix_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h1 _ ↦ hw fun j ↦ h1 j.1 (Nat.succ_lt_succ j.isLt)
      rw [hemp]; exact isClopen_empty

/-- Continuous restriction of the zero-potential transfer operator using the clopen tube
`sftNbhd C ε` instead of the closed maximal invariant subset `maxInvNbhd T C ε`. -/
@[expose] noncomputable def sftNbhdTransferOp [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ)
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) (x : Dynamics.OneSidedMarkovSpace T) : ℝ := by
  classical
  exact ∑ a : ι,
    if ha : T a (x.1 0) then
      if Dynamics.oneSidedMarkovCons a x ha ∈ sftNbhd C ε then
        φ (Dynamics.oneSidedMarkovCons a x ha)
      else 0
    else 0

lemma sftNbhdTransferOp_apply [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ)
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) (x : Dynamics.OneSidedMarkovSpace T) :
    sftNbhdTransferOp T C ε φ x =
      (by
        classical
        exact ∑ a : ι,
          if ha : T a (x.1 0) then
            if Dynamics.oneSidedMarkovCons a x ha ∈ sftNbhd C ε then
              φ (Dynamics.oneSidedMarkovCons a x ha)
            else 0
          else 0) := by
  unfold sftNbhdTransferOp; rfl

private lemma continuous_sftNbhdTransferOp [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (C : Set (Dynamics.OneSidedMarkovSpace T))
    {ε : ℝ} (hε : 0 < ε) {φ : Dynamics.OneSidedMarkovSpace T → ℝ} (hφ : Continuous φ) :
    Continuous (sftNbhdTransferOp T C ε φ) := by
  classical
  let X := Dynamics.OneSidedMarkovSpace T
  have heq : sftNbhdTransferOp T C ε φ = fun x : X ↦
      ∑ a : ι, ({z : X | T a (z.1 0) ∧ branchWordCons T 1 (fun _ ↦ a) z ∈ sftNbhd C ε}).indicator
        (φ ∘ branchWordCons T 1 (fun _ ↦ a)) x := by
    ext x; rw [sftNbhdTransferOp_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : T a (x.1 0)
    · have hbr := branchWordCons_one T a x ha
      by_cases hS : Dynamics.oneSidedMarkovCons a x ha ∈ sftNbhd C ε
      · have hmem : x ∈ {z : X | T a (z.1 0) ∧
            branchWordCons T 1 (fun _ ↦ a) z ∈ sftNbhd C ε} := ⟨ha, hbr ▸ hS⟩
        rw [dite_eq_left ha, ite_eq_left hS, Set.indicator_of_mem hmem, Function.comp_apply, hbr]
      · have hnmem : x ∉ {z : X | T a (z.1 0) ∧
            branchWordCons T 1 (fun _ ↦ a) z ∈ sftNbhd C ε} := fun h ↦ hS (hbr ▸ h.2)
        rw [dite_eq_left ha, ite_eq_right hS, Set.indicator_of_notMem hnmem]
    · have hnmem : x ∉ {z : X | T a (z.1 0) ∧
          branchWordCons T 1 (fun _ ↦ a) z ∈ sftNbhd C ε} := fun h ↦ ha h.1
      rw [dite_eq_right ha, Set.indicator_of_notMem hnmem]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun a _ ↦ ?_
  have hset_clopen : IsClopen {z : X | T a (z.1 0) ∧
      branchWordCons T 1 (fun _ ↦ a) z ∈ sftNbhd C ε} :=
    (isClopen_sftCoordPred T (T a)).inter
      ((isClopen_sftNbhd C hε).preimage (continuous_branchWordCons T 1 (fun _ ↦ a)))
  exact hset_clopen.continuous_indicator (hφ.comp (continuous_branchWordCons T 1 (fun _ ↦ a)))

private lemma sftNbhdTransferOp_eq_nbhdTransferOp [Fintype ι] (T : ι → ι → Prop)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ}
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ maxInvNbhd T C ε) :
    sftNbhdTransferOp T C ε φ x = nbhdTransferOp T (maxInvNbhd T C ε) φ x := by
  classical
  rw [sftNbhdTransferOp_apply, nbhdTransferOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : T a (x.1 0)
  · rw [dite_eq_left ha, dite_eq_left ha]
    have hiff : Dynamics.oneSidedMarkovCons a x ha ∈ sftNbhd C ε ↔
        Dynamics.oneSidedMarkovCons a x ha ∈ maxInvNbhd T C ε := by
      refine ⟨fun h k ↦ ?_, fun h ↦ h 0⟩
      cases k with
      | zero => exact h
      | succ r =>
        rw [Function.iterate_succ_apply, shift_oneSidedMarkovCons]
        exact hx r
    simp only [hiff]
  · rw [dite_eq_right ha, dite_eq_right ha]

private noncomputable def maxInvPrefixSum [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ)
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : Dynamics.OneSidedMarkovSpace T) : ℝ := by
  classical
  exact ∑ w : Fin n → ι,
    if hw : Dynamics.IsOneSidedPrefix T n x w then
      if Dynamics.oneSidedPrefixCons w x hw ∈ maxInvNbhd T C ε then
        φ (Dynamics.oneSidedPrefixCons w x hw)
      else 0
    else 0

private lemma maxInvPrefixSum_apply [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (ε : ℝ)
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : Dynamics.OneSidedMarkovSpace T) :
    maxInvPrefixSum T C ε φ n x =
      (by
        classical
        exact ∑ w : Fin n → ι,
          if hw : Dynamics.IsOneSidedPrefix T n x w then
            if Dynamics.oneSidedPrefixCons w x hw ∈ maxInvNbhd T C ε then
              φ (Dynamics.oneSidedPrefixCons w x hw)
            else 0
          else 0) := by
  unfold maxInvPrefixSum; rfl

private lemma sftNbhdTransferOp_iterate_eq_sum_prefixes [Fintype ι] (T : ι → ι → Prop)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} {ε : ℝ}
    (φ : Dynamics.OneSidedMarkovSpace T → ℝ) (n : ℕ)
    {x : Dynamics.OneSidedMarkovSpace T} (hx : x ∈ maxInvNbhd T C ε) :
    (sftNbhdTransferOp T C ε)^[n] φ x = maxInvPrefixSum T C ε φ n x := by
  classical
  rw [maxInvPrefixSum_apply]
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply]
    rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (funext fun i ↦ i.elim0) hw)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hp : Dynamics.IsOneSidedPrefix T 0 x Fin.elim0 := ⟨fun _ hk ↦ by omega, fun h ↦ by omega⟩
    have hcons : Dynamics.oneSidedPrefixCons Fin.elim0 x hp = x :=
      Subtype.ext (funext fun k ↦ by simp)
    rw [dite_eq_left hp, hcons, ite_eq_left hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', sftNbhdTransferOp_apply]
    let e : (Fin (k + 1) → ι) ≃ (ι × (Fin k → ι)) :=
      ⟨fun w ↦ (w (Fin.last k), Fin.init w), fun p ↦ Fin.snoc p.2 p.1, Fin.snoc_init_self,
        fun ⟨a, v⟩ ↦ Prod.ext (by simp [Fin.snoc]) (by ext i; simp [Fin.init, Fin.snoc])⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : T a (x.1 0)
    · rw [dite_eq_left ha]
      have hiff_cons : Dynamics.oneSidedMarkovCons a x ha ∈ sftNbhd C ε ↔
          Dynamics.oneSidedMarkovCons a x ha ∈ maxInvNbhd T C ε := by
        refine ⟨fun h r ↦ ?_, fun h ↦ h 0⟩
        cases r with
        | zero => exact h
        | succ m => rw [Function.iterate_succ_apply, shift_oneSidedMarkovCons]; exact hx m
      by_cases hax : Dynamics.oneSidedMarkovCons a x ha ∈ maxInvNbhd T C ε
      · rw [ite_eq_left (hiff_cons.mpr hax), ih hax]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [e, Equiv.coe_fn_symm_mk]
        have hiff : Dynamics.IsOneSidedPrefix T (k + 1) x (Fin.snoc v a) ↔
            Dynamics.IsOneSidedPrefix T k (Dynamics.oneSidedMarkovCons a x ha) v :=
          ⟨fun hw ↦ ⟨fun j hj ↦ by
                simpa [Fin.snoc, show j < k by omega, hj] using hw.1 j (by omega),
              fun _ ↦ by
                rw [Dynamics.oneSidedMarkovCons_val_zero]
                convert hw.1 (k - 1) (by omega) using 1
                · simp [Fin.snoc, show k - 1 < k by omega]
                · simp [Fin.snoc, show k - 1 + 1 = k by omega]⟩,
            fun hv ↦ ⟨fun j hj ↦ by
              by_cases hjk : j + 1 < k
              · simpa [Fin.snoc, show j < k by omega, hjk] using hv.1 j hjk
              · have h2 := hv.2 (by omega)
                rw [Dynamics.oneSidedMarkovCons_val_zero] at h2
                simp only [Fin.snoc, show j < k by omega, hjk, ↓reduceDIte]
                convert h2 using 1
                · simp [show j = k - 1 by omega]
                · simp,
              fun _ ↦ by simpa [Fin.snoc] using ha⟩⟩
        by_cases hv : Dynamics.IsOneSidedPrefix T k (Dynamics.oneSidedMarkovCons a x ha) v
        · have hw : Dynamics.IsOneSidedPrefix T (k + 1) x (Fin.snoc v a) := hiff.mpr hv
          have hcons_eq : Dynamics.oneSidedPrefixCons (Fin.snoc v a) x hw =
              Dynamics.oneSidedPrefixCons v (Dynamics.oneSidedMarkovCons a x ha) hv := by
            ext j
            by_cases hj : j < k
            · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.lt_succ_of_lt hj),
                Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hj]
              simp [Fin.snoc, hj]
            · by_cases hjk : j = k
              · subst hjk
                rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.lt_succ_self j),
                  Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ le_rfl, Nat.sub_self,
                  Dynamics.oneSidedMarkovCons_val_zero]
                simp [Fin.snoc]
              · have hge : k + 1 ≤ j := by omega
                rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge,
                  Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ (by omega)]
                rw [show j - k = (j - (k + 1)) + 1 by omega,
                  Dynamics.oneSidedMarkovCons_val_succ]
          rw [dite_eq_left hv, dite_eq_left hw]; simp only [hcons_eq]
        · rw [dite_eq_right hv, dite_eq_right (mt hiff.mp hv)]
      · rw [ite_eq_right (mt hiff_cons.mp hax)]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        dsimp only [e, Equiv.coe_fn_symm_mk]
        split_ifs with hw hmem
        · exfalso; apply hax
          have hshift_eq : (Dynamics.oneSidedMarkovShift T)^[k]
              (Dynamics.oneSidedPrefixCons (Fin.snoc v a) x hw) =
              Dynamics.oneSidedMarkovCons a x ha := by
            ext j
            rw [Dynamics.oneSidedMarkovShift_iterate_val_apply]
            cases j with
            | zero =>
              rw [zero_add, Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.lt_succ_self k)]
              simp [Fin.snoc, Dynamics.oneSidedMarkovCons_def]
            | succ r =>
              rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ (by omega),
                show r + 1 + k - (k + 1) = r by omega, Dynamics.oneSidedMarkovCons_val_succ]
          rw [← hshift_eq]
          exact (maxInvNbhd_mapsTo C ε).iterate k hmem
        · rfl
        · rfl
    · rw [dite_eq_right ha]
      symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      dsimp only [e, Equiv.coe_fn_symm_mk]
      have hno : ¬ Dynamics.IsOneSidedPrefix T (k + 1) x (Fin.snoc v a) := by
        intro hw
        have hlast := hw.2 (Nat.succ_pos k)
        simp only [Fin.snoc, Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte] at hlast
        exact ha hlast
      rw [dite_eq_right hno]

end NbhdTransferExtension

section LimitMeasureInequality

variable {ι : Type*}

/-- Sum of weighted `H` values along length-`N₁` preimages escaping the $\varepsilon_1$-tube
around `C` (`equja1-nono`–`equja3-nono` RHS integrand). -/
@[expose] noncomputable def escapePrefixSum [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (N₁ : ℕ) (ε₁ β : ℝ)
    (A H : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x : Dynamics.OneSidedMarkovSpace T) : ℝ := by
  classical
  exact ∑ w : Fin N₁ → ι,
    if hw : Dynamics.IsOneSidedPrefix T N₁ x w then
      if Dynamics.oneSidedPrefixCons w x hw ∉ sftNbhd C ε₁ then
        Real.exp (β * birkhoffSum (Dynamics.oneSidedMarkovShift T) A N₁
          (Dynamics.oneSidedPrefixCons w x hw)) * H (Dynamics.oneSidedPrefixCons w x hw)
      else 0
    else 0

lemma escapePrefixSum_apply [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (N₁ : ℕ) (ε₁ β : ℝ)
    (A H : Dynamics.OneSidedMarkovSpace T → ℝ)
    (x : Dynamics.OneSidedMarkovSpace T) :
    escapePrefixSum T C N₁ ε₁ β A H x =
      (by
        classical
        exact ∑ w : Fin N₁ → ι,
          if hw : Dynamics.IsOneSidedPrefix T N₁ x w then
            if Dynamics.oneSidedPrefixCons w x hw ∉ sftNbhd C ε₁ then
              Real.exp (β * birkhoffSum (Dynamics.oneSidedMarkovShift T) A N₁
                (Dynamics.oneSidedPrefixCons w x hw)) * H (Dynamics.oneSidedPrefixCons w x hw)
            else 0
          else 0) := by
  unfold escapePrefixSum; rfl

private lemma escapePrefixSum_nonneg [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (N₁ : ℕ) (ε₁ β : ℝ)
    (A H : Dynamics.OneSidedMarkovSpace T → ℝ) (hH : ∀ y, 0 ≤ H y)
    (x : Dynamics.OneSidedMarkovSpace T) :
    0 ≤ escapePrefixSum T C N₁ ε₁ β A H x := by
  classical
  rw [escapePrefixSum_apply]
  refine Finset.sum_nonneg fun w _ ↦ ?_
  split_ifs <;> first
    | exact le_rfl
    | exact mul_nonneg (Real.exp_pos _).le (hH _)

private lemma le_escapePrefixSum_of_prefix [Fintype ι] (T : ι → ι → Prop)
    (C : Set (Dynamics.OneSidedMarkovSpace T)) (N₁ : ℕ) (ε₁ β : ℝ)
    (A H : Dynamics.OneSidedMarkovSpace T → ℝ) (hH : ∀ y, 0 ≤ H y)
    {x : Dynamics.OneSidedMarkovSpace T} {w : Fin N₁ → ι}
    (hw : Dynamics.IsOneSidedPrefix T N₁ x w)
    (hnot : Dynamics.oneSidedPrefixCons w x hw ∉ sftNbhd C ε₁) :
    Real.exp (β * birkhoffSum (Dynamics.oneSidedMarkovShift T) A N₁
      (Dynamics.oneSidedPrefixCons w x hw)) * H (Dynamics.oneSidedPrefixCons w x hw) ≤
        escapePrefixSum T C N₁ ε₁ β A H x := by
  classical
  rw [escapePrefixSum_apply]
  have hsingle := Finset.single_le_sum (f := fun v : Fin N₁ → ι ↦
    if hv : Dynamics.IsOneSidedPrefix T N₁ x v then
      if Dynamics.oneSidedPrefixCons v x hv ∉ sftNbhd C ε₁ then
        Real.exp (β * birkhoffSum (Dynamics.oneSidedMarkovShift T) A N₁
          (Dynamics.oneSidedPrefixCons v x hv)) * H (Dynamics.oneSidedPrefixCons v x hv)
      else 0
    else 0)
    (fun v _ ↦ by
      split_ifs <;> first
        | exact le_rfl
        | exact mul_nonneg (Real.exp_pos _).le (hH _))
    (Finset.mem_univ w)
  rwa [dite_eq_left hw, ite_eq_left hnot] at hsingle

private lemma continuous_escapePrefixSum [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (C : Set (Dynamics.OneSidedMarkovSpace T))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (A H : Dynamics.OneSidedMarkovSpace T → ℝ)
    (hA_cont : Continuous A) (hH_cont : Continuous H) (β : ℝ) (N₁ : ℕ) :
    Continuous (escapePrefixSum T C N₁ ε₁ β A H) := by
  classical
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have heq : escapePrefixSum T C N₁ ε₁ β A H =
      fun x : X ↦ ∑ w : Fin N₁ → ι,
        ({z : X | Dynamics.IsOneSidedPrefix T N₁ z w ∧
            branchWordCons T N₁ w z ∉ sftNbhd C ε₁}).indicator
          (fun z ↦ Real.exp (β * birkhoffSum σ A N₁ (branchWordCons T N₁ w z)) *
            H (branchWordCons T N₁ w z)) x := by
    ext x
    rw [escapePrefixSum_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : Dynamics.IsOneSidedPrefix T N₁ x w
    · have hbr := branchWordCons_eq_oneSidedPrefixCons hw
      by_cases hnot : Dynamics.oneSidedPrefixCons w x hw ∉ sftNbhd C ε₁
      · have hmem : x ∈ {z : X | Dynamics.IsOneSidedPrefix T N₁ z w ∧
            branchWordCons T N₁ w z ∉ sftNbhd C ε₁} := ⟨hw, hbr ▸ hnot⟩
        rw [dite_eq_left hw, ite_eq_left hnot, Set.indicator_of_mem hmem, hbr]
      · have hnmem : x ∉ {z : X | Dynamics.IsOneSidedPrefix T N₁ z w ∧
            branchWordCons T N₁ w z ∉ sftNbhd C ε₁} := fun h ↦ hnot (hbr ▸ h.2)
        rw [dite_eq_left hw, ite_eq_right hnot, Set.indicator_of_notMem hnmem]
    · have hnmem : x ∉ {z : X | Dynamics.IsOneSidedPrefix T N₁ z w ∧
          branchWordCons T N₁ w z ∉ sftNbhd C ε₁} := fun h ↦ hw h.1
      rw [dite_eq_right hw, Set.indicator_of_notMem hnmem]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun w _ ↦ ?_
  have hclopen : IsClopen {z : X | Dynamics.IsOneSidedPrefix T N₁ z w ∧
      branchWordCons T N₁ w z ∉ sftNbhd C ε₁} :=
    (isClopen_sftPrefix' T N₁ w).inter
      ((isClopen_sftNbhd C hε₁).compl.preimage (continuous_branchWordCons T N₁ w))
  have hbirk_cont : Continuous (fun z : X ↦ birkhoffSum σ A N₁ (branchWordCons T N₁ w z)) := by
    simp only [birkhoffSum]
    exact continuous_finsetSum (Finset.range N₁) fun k _ ↦
      hA_cont.comp (((Dynamics.continuous_oneSidedMarkovShift T).iterate k).comp
        (continuous_branchWordCons T N₁ w))
  have hf_cont : Continuous (fun z : X ↦
      Real.exp (β * birkhoffSum σ A N₁ (branchWordCons T N₁ w z)) *
        H (branchWordCons T N₁ w z)) :=
    (Real.continuous_exp.comp (continuous_const.mul hbirk_cont)).mul
      (hH_cont.comp (continuous_branchWordCons T N₁ w))
  exact hclopen.continuous_indicator hf_cont

private lemma birkhoffSum_ge_of_mem_maxInvNbhd
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC_sub : C ⊆ aubrySet T A)
    {ε : ℝ} {N₁ : ℕ} {y : Dynamics.OneSidedMarkovSpace T} (hy : y ∈ maxInvNbhd T C ε) :
    -((N₁ : ℝ) * (Dynamics.oneSidedHolderSeminorm (1 / 2) A * ε)) ≤
      birkhoffSum (Dynamics.oneSidedMarkovShift T) A N₁ y := by
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hstep : ∀ j : ℕ, -(CA * ε) ≤ A ((Dynamics.oneSidedMarkovShift T)^[j] y) := by
    intro j
    obtain ⟨c, hcC, hdc⟩ := hy j
    have hAc : A c = 0 := potential_eq_zero_of_mem_aubrySet hA hA_nonpos (hC_sub hcC)
    have hdiff := abs_sub_le_oneSidedHolderSeminorm_mul_sftDist hA
      ((Dynamics.oneSidedMarkovShift T)^[j] y) c
    rw [hAc, sub_zero] at hdiff
    have hmul : CA * sftDist ((Dynamics.oneSidedMarkovShift T)^[j] y) c ≤ CA * ε :=
      mul_le_mul_of_nonneg_left hdc.le (Dynamics.oneSidedHolderSeminorm_nonneg (by norm_num) A)
    linarith [(abs_le.mp hdiff).1]
  rw [birkhoffSum]
  calc -((N₁ : ℝ) * (CA * ε)) = ∑ _j ∈ Finset.range N₁, -(CA * ε) := by simp
    _ ≤ ∑ j ∈ Finset.range N₁, A ((Dynamics.oneSidedMarkovShift T)^[j] y) :=
        Finset.sum_le_sum fun j _ ↦ hstep j

/-- Equations `equja1-nono`, `equja2-nono`, and `equja3-nono` (Section 3.2, lines 941–960):
for an irreducible component $C_i$, there exists a single Borel probability measure $\nu_{1/\infty}$
supported in $C_i$ satisfying the $(N_1, \varepsilon_1)$ inequality uniformly across all
$(N_1, \varepsilon_1, \beta)$. -/
theorem exists_limitMeasure_ineq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C_i : Set (Dynamics.OneSidedMarkovSpace T)} (hC_i : IsIrreducibleComponent T A C_i) :
    ∃ ν_inf : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T),
      (ν_inf : Measure (Dynamics.OneSidedMarkovSpace T)) C_i = 1 ∧
      (ν_inf : Measure (Dynamics.OneSidedMarkovSpace T)).support ⊆ C_i ∧
      ∀ (N₁ : ℕ) (_ : 1 ≤ N₁) (ε₁ : ℝ) (_ : 0 < ε₁) (β lam : ℝ)
        (H : Dynamics.OneSidedMarkovSpace T → ℝ)
        (m ν : Measure (Dynamics.OneSidedMarkovSpace T))
        (νHat : Measure (Dynamics.TwoSidedMarkovSpace T)),
        Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (β • A) lam H m ν νHat →
        (Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β • A) -
            subshiftEntropy T C_i)) - 1) *
          Real.exp ((N₁ : ℝ) * subshiftEntropy T C_i) *
            ∫ x, H x ∂(ν_inf : Measure (Dynamics.OneSidedMarkovSpace T)) ≥
        ∫ x, escapePrefixSum T C_i N₁ ε₁ β A H x
          ∂(ν_inf : Measure (Dynamics.OneSidedMarkovSpace T)) := by
  classical
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have : Nonempty X := Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨x₀, hx₀, rfl⟩ := hC_i
  let C : Set X := {y : X | aubryRel T A x₀ y}
  have hC_comp : IsIrreducibleComponent T A C := ⟨x₀, hx₀, rfl⟩
  have hC_sub : C ⊆ aubrySet T A := fun _ hy ↦ mem_aubrySet_right_of_aubryRel hA hA_nonpos hy
  have hC_ne : C.Nonempty := ⟨x₀, aubryRel_refl_of_mem_aubrySet hx₀⟩
  have hC_inv : MapsTo σ C C := mapsTo_shift_irreducibleComponent hA hA_nonpos hC_comp
  have hC_closed : IsClosed C := isClosed_irreducibleComponent hprim hA hA_nonpos hC_comp
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < εSeq n := by dsimp [εSeq]; positivity
  have hconf (n : ℕ) :=
    exists_conformal_eigenmeasure_maxInvNbhd T hC_closed hC_ne hC_inv (hε_pos n)
  let νSeq : ℕ → ProbabilityMeasure X := fun n ↦ (hconf n).choose
  have hν_mass (n : ℕ) : (νSeq n : Measure X) (maxInvNbhd T C (εSeq n)) = 1 :=
    (hconf n).choose_spec.1
  have hν_eig (n : ℕ) : ∀ φ : X → ℝ, Continuous φ →
      Real.exp (subshiftEntropy T (maxInvNbhd T C (εSeq n))) * ∫ x, φ x ∂(νSeq n : Measure X) =
      ∫ x, nbhdTransferOp T (maxInvNbhd T C (εSeq n)) φ x ∂(νSeq n : Measure X) :=
    (hconf n).choose_spec.2.2
  have hν_eig_cont (n : ℕ) (φ : X → ℝ) (hφ : Continuous φ) :
      Real.exp (subshiftEntropy T (maxInvNbhd T C (εSeq n))) * ∫ x, φ x ∂(νSeq n : Measure X) =
      ∫ x, sftNbhdTransferOp T C (εSeq n) φ x ∂(νSeq n : Measure X) := by
    rw [hν_eig n φ hφ]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂(νSeq n : Measure X), x ∈ maxInvNbhd T C (εSeq n) :=
      ae_iff.mpr (by
        change (νSeq n : Measure X) (maxInvNbhd T C (εSeq n))ᶜ = 0
        rw [prob_compl_eq_zero_iff (isClosed_maxInvNbhd C (hε_pos n)).measurableSet]
        exact hν_mass n)
    exact hae.mono fun x hx ↦ (sftNbhdTransferOp_eq_nbhdTransferOp T φ hx).symm
  have hν_eig_iter (n k : ℕ) (φ : X → ℝ) (hφ : Continuous φ) :
      Real.exp ((k : ℝ) * subshiftEntropy T (maxInvNbhd T C (εSeq n))) *
        ∫ x, φ x ∂(νSeq n : Measure X) =
      ∫ x, (sftNbhdTransferOp T C (εSeq n))^[k] φ x ∂(νSeq n : Measure X) := by
    induction k generalizing φ with
    | zero => simp
    | succ r ih =>
      have hLφ : Continuous (sftNbhdTransferOp T C (εSeq n) φ) :=
        continuous_sftNbhdTransferOp T C (hε_pos n) hφ
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_assoc,
        hν_eig_cont n φ hφ, mul_comm (Real.exp (r * _)), ← mul_comm (Real.exp _),
        ih _ hLφ, Function.iterate_succ_apply]
  obtain ⟨ν_inf, sub, hsub_mono, hlim⟩ := exists_weakLimit_probMeasure νSeq
  have hν_sub_mass (k : ℕ) :
      (νSeq (sub k) : Measure X) (maxInvNbhd T C (1 / (k + 1 : ℝ))) = 1 := by
    have hle_eps : εSeq (sub k) ≤ 1 / (k + 1 : ℝ) := by
      dsimp [εSeq]
      have hk_le : k ≤ sub k := hsub_mono.id_le k
      gcongr
    have hsub_nbhd : maxInvNbhd T C (εSeq (sub k)) ⊆ maxInvNbhd T C (1 / (k + 1 : ℝ)) :=
      fun _ hy r ↦ let ⟨c, hc, hd⟩ := hy r; ⟨c, hc, hd.trans_le hle_eps⟩
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      ((hν_mass (sub k)).symm.trans_le (measure_mono hsub_nbhd))
  obtain ⟨hC_one, _, hsupp_sub, _⟩ :=
    support_weakLimit_conformal hC_closed.isCompact hν_sub_mass hlim
  refine ⟨ν_inf, hC_one, hsupp_sub, fun N₁ _ ε₁ hε₁ β lam H m ν νHat hRG ↦ ?_⟩
  let CA := Dynamics.oneSidedHolderSeminorm (1 / 2) A
  have hA_cont : Continuous A := hA.continuous (by norm_num)
  have hH_cont : Continuous H := hRG.isOneSidedHolder_eigenfunc.continuous (by norm_num)
  have hiter (k_it : ℕ) : ∀ z : X,
      (Dynamics.sftTransferOp T (β • A))^[k_it] H z = lam ^ k_it * H z := by
    induction k_it with
    | zero => intro z; simp
    | succ r ih_r =>
      intro z
      rw [Function.iterate_succ_apply, funext fun w ↦ hRG.sftTransferOp_eigenfunc w]
      have hsmul (s : ℕ) : ∀ (f : X → ℝ) (y : X),
          (Dynamics.sftTransferOp T (β • A))^[s] (lam • f) y =
            lam * (Dynamics.sftTransferOp T (β • A))^[s] f y := by
        induction s with
        | zero => intro f y; rfl
        | succ m ihm =>
          intro f y
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            show (Dynamics.sftTransferOp T (β • A))^[m] (lam • f) =
              lam • (Dynamics.sftTransferOp T (β • A))^[m] f from funext (ihm f),
            Dynamics.sftTransferOp_smul]
      change (Dynamics.sftTransferOp T (β • A))^[r] (lam • H) z = lam ^ (r + 1) * H z
      rw [hsmul r H z, ih_r z]; ring
  let escapeSum : X → ℝ := escapePrefixSum T C N₁ ε₁ β A H
  have hescape_cont : Continuous escapeSum :=
    continuous_escapePrefixSum T C hε₁ A H hA_cont hH_cont β N₁
  have hε_lim : Tendsto (fun k ↦ εSeq (sub k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop
  have hM_ev : ∀ᶠ k in atTop, εSeq (sub k) ≤ ε₁ :=
    (hε_lim.eventually (gt_mem_nhds hε₁)).mono fun _ h ↦ h.le
  have hstep_ineq : ∀ᶠ k in atTop,
      Real.exp (-(|β| * (N₁ : ℝ) * (CA * εSeq (sub k)))) *
          Real.exp ((N₁ : ℝ) * subshiftEntropy T (maxInvNbhd T C (εSeq (sub k)))) *
          ∫ x, H x ∂(νSeq (sub k) : Measure X) +
        ∫ x, escapeSum x ∂(νSeq (sub k) : Measure X) ≤
      Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) *
        ∫ x, H x ∂(νSeq (sub k) : Measure X) := by
    refine hM_ev.mono fun k hkε ↦ ?_
    let n := sub k
    let ε := εSeq n
    let c := Real.exp (-(|β| * (N₁ : ℝ) * (CA * ε)))
    have hc_nn : 0 ≤ c := (Real.exp_pos _).le
    have hK_ae : ∀ᵐ x ∂(νSeq n : Measure X), x ∈ maxInvNbhd T C ε :=
      ae_iff.mpr (by
        change (νSeq n : Measure X) (maxInvNbhd T C ε)ᶜ = 0
        rw [prob_compl_eq_zero_iff (isClosed_maxInvNbhd C (hε_pos n)).measurableSet]
        exact hν_mass n)
    have hpt : ∀ x ∈ maxInvNbhd T C ε,
        c * (sftNbhdTransferOp T C ε)^[N₁] H x + escapeSum x ≤
          Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) * H x := by
      intro x hx
      have hLHS : (Dynamics.sftTransferOp T (β • A))^[N₁] H x =
          Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) * H x := by
        rw [hiter N₁ x, hRG.sftTopologicalPressure_eq_log_eigval, mul_comm (N₁ : ℝ),
          Real.exp_mul, Real.exp_log hRG.eigval_pos, Real.rpow_natCast]
      rw [← hLHS, Dynamics.sftTransferOp_iterate_eq_sum_prefixes,
        sftNbhdTransferOp_iterate_eq_sum_prefixes T H N₁ hx, maxInvPrefixSum_apply]
      dsimp only [escapeSum]; rw [escapePrefixSum_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hw : Dynamics.IsOneSidedPrefix T N₁ x w
      · let y := Dynamics.oneSidedPrefixCons w x hw
        have hy_H : 0 ≤ H y := (hRG.eigenfunc_pos y).le
        have hsum_eq : birkhoffSum σ (β • A) N₁ y = β * birkhoffSum σ A N₁ y := by
          simp [birkhoffSum, Finset.mul_sum]
        rw [dite_eq_left hw, dite_eq_left hw, dite_eq_left hw]
        by_cases hyK : y ∈ maxInvNbhd T C ε
        · have hy_sft1 : y ∈ sftNbhd C ε₁ := sftNbhd_mono Set.Subset.rfl hkε (hyK 0)
          rw [ite_eq_left hyK, ite_eq_right (not_not.mpr hy_sft1), add_zero, hsum_eq]
          have hA_lo := birkhoffSum_ge_of_mem_maxInvNbhd (N₁ := N₁) hA hA_nonpos hC_sub hyK
          have hA_hi : birkhoffSum σ A N₁ y ≤ 0 :=
            Finset.sum_nonpos fun _ _ ↦ hA_nonpos _
          have habs_birk : |birkhoffSum σ A N₁ y| ≤ (N₁ : ℝ) * (CA * ε) := by
            rw [abs_of_nonpos hA_hi]; linarith
          have hβb_ge : -(|β| * ((N₁ : ℝ) * (CA * ε))) ≤ β * birkhoffSum σ A N₁ y := by
            have h1 : |β * birkhoffSum σ A N₁ y| ≤ |β| * ((N₁ : ℝ) * (CA * ε)) := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_birk (abs_nonneg β)
            exact (abs_le.mp h1).1
          have hexp_le : c ≤ Real.exp (β * birkhoffSum σ A N₁ y) := by
            dsimp [c]; refine Real.exp_le_exp.mpr ?_; rw [mul_assoc]; linarith
          exact mul_le_mul_of_nonneg_right hexp_le hy_H
        · rw [ite_eq_right hyK, mul_zero, zero_add, hsum_eq]
          by_cases hy1 : y ∉ sftNbhd C ε₁
          · rw [ite_eq_left hy1]
          · rw [ite_eq_right hy1]; positivity
      · rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw]; simp
    have hiter_cont (m_it : ℕ) : Continuous ((sftNbhdTransferOp T C ε)^[m_it] H) := by
      induction m_it with
      | zero => exact hH_cont
      | succ r ihr =>
        rw [Function.iterate_succ_apply']
        exact continuous_sftNbhdTransferOp T C (hε_pos n) ihr
    have hcont_lhs : Continuous (fun x ↦ c * (sftNbhdTransferOp T C ε)^[N₁] H x + escapeSum x) :=
      (continuous_const.mul (hiter_cont N₁)).add hescape_cont
    have hcont_rhs : Continuous (fun x ↦
        Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) * H x) :=
      continuous_const.mul hH_cont
    have hint_le := integral_mono_ae
      (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hK_ae.mono hpt)
    have hiter_int : Integrable ((sftNbhdTransferOp T C ε)^[N₁] H) (νSeq n : Measure X) :=
      (hiter_cont N₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add ((hiter_int.const_mul c))
        (hescape_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_const_mul, integral_const_mul] at hint_le
    rw [← hν_eig_iter n N₁ H hH_cont] at hint_le
    linarith
  have hfH_lim : Tendsto (fun k ↦ ∫ x, H x ∂(νSeq (sub k) : Measure X)) atTop
      (𝓝 (∫ x, H x ∂(ν_inf : Measure X))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (BoundedContinuousFunction.mkOfCompact ⟨H, hH_cont⟩)
  have hfE_lim : Tendsto (fun k ↦ ∫ x, escapeSum x ∂(νSeq (sub k) : Measure X)) atTop
      (𝓝 (∫ x, escapeSum x ∂(ν_inf : Measure X))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (BoundedContinuousFunction.mkOfCompact ⟨escapeSum, hescape_cont⟩)
  have hent_lim : Tendsto (fun k ↦ subshiftEntropy T (maxInvNbhd T C (εSeq (sub k)))) atTop
      (𝓝 (subshiftEntropy T C)) :=
    (tendsto_subshiftEntropy_maxInvNbhd hC_ne hC_inv).comp hsub_mono.tendsto_atTop
  have hc_lim : Tendsto (fun k ↦ Real.exp (-(|β| * (N₁ : ℝ) * (CA * εSeq (sub k))))) atTop
      (𝓝 1) := by
    have h0 : Tendsto (fun k ↦ -(|β| * (N₁ : ℝ) * (CA * εSeq (sub k)))) atTop (𝓝 0) := by
      simpa [mul_assoc] using (((hε_lim.const_mul CA).const_mul (N₁ : ℝ)).const_mul |β|).neg
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
  have hLHS_lim : Tendsto (fun k ↦
      Real.exp (-(|β| * (N₁ : ℝ) * (CA * εSeq (sub k)))) *
          Real.exp ((N₁ : ℝ) * subshiftEntropy T (maxInvNbhd T C (εSeq (sub k)))) *
          ∫ x, H x ∂(νSeq (sub k) : Measure X) +
        ∫ x, escapeSum x ∂(νSeq (sub k) : Measure X)) atTop
      (𝓝 (Real.exp ((N₁ : ℝ) * subshiftEntropy T C) * ∫ x, H x ∂(ν_inf : Measure X) +
        ∫ x, escapeSum x ∂(ν_inf : Measure X))) := by
    have hexp_ent : Tendsto (fun k ↦
        Real.exp ((N₁ : ℝ) * subshiftEntropy T (maxInvNbhd T C (εSeq (sub k))))) atTop
        (𝓝 (Real.exp ((N₁ : ℝ) * subshiftEntropy T C))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hent_lim.const_mul (N₁ : ℝ))
    simpa [one_mul] using ((hc_lim.mul hexp_ent).mul hfH_lim).add hfE_lim
  have hRHS_lim : Tendsto (fun k ↦
      Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) *
        ∫ x, H x ∂(νSeq (sub k) : Measure X)) atTop
      (𝓝 (Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) *
        ∫ x, H x ∂(ν_inf : Measure X))) :=
    hfH_lim.const_mul _
  have hfin := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hstep_ineq
  have hdiff_id : (Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β • A) -
      subshiftEntropy T C)) - 1) * Real.exp ((N₁ : ℝ) * subshiftEntropy T C) =
      Real.exp ((N₁ : ℝ) * Dynamics.sftTopologicalPressure T (β • A)) -
        Real.exp ((N₁ : ℝ) * subshiftEntropy T C) := by
    rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
  have hgoal : (Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β • A) -
      subshiftEntropy T C)) - 1) * Real.exp ((N₁ : ℝ) * subshiftEntropy T C) *
      ∫ x, H x ∂(ν_inf : Measure X) ≥
      ∫ x, escapeSum x ∂(ν_inf : Measure X) := by
    rw [hdiff_id]; linarith [hfin]
  exact hgoal

end LimitMeasureInequality

section MainEstimateProp

variable {ι : Type*}

/-- **Claim `claimbypro`** (Section 3.2.4, lines 1051–1054): whenever $\Omega_i \ne X$, there
exists a uniform integer $N_0 \ge 1$ such that every $x \in \Omega_i$ has a preimage
$x' \in \Omega_i$ of order $k < N_0$ ($k \le N_0 - 1$) which itself admits a 1-step preimage
$z \notin \Omega_i$. -/
theorem exists_escape_preimage_bound [Fintype ι] [DecidableEq ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C_i : Set (Dynamics.OneSidedMarkovSpace T)} (hC_i : IsIrreducibleComponent T A C_i)
    (hne_univ : C_i ≠ Set.univ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x ∈ C_i,
      ∃ (k : ℕ) (x' z : Dynamics.OneSidedMarkovSpace T),
        k < N₀ ∧ x' ∈ C_i ∧
        (Dynamics.oneSidedMarkovShift T)^[k] x' = x ∧
        Dynamics.oneSidedMarkovShift T z = x' ∧ z ∉ C_i := by
  classical
  have hC_closed := isClosed_irreducibleComponent hprim hA hA_nonpos hC_i
  obtain ⟨ε₀, hε₀, hsft_ne⟩ := exists_sftNbhd_ne_univ hC_closed hne_univ
  obtain ⟨N₀, hN₀_pos, hesc⟩ := exists_escape_time_of_ssubset hprim hε₀ hsft_ne
  refine ⟨N₀, hN₀_pos, fun x hx ↦ ?_⟩
  have hx_max : x ∈ maxInvNbhd T C_i ε₀ :=
    subset_maxInvNbhd (mapsTo_shift_irreducibleComponent hA hA_nonpos hC_i) hε₀ hx
  obtain ⟨y, hy_shift, hy_sft, _⟩ := hesc x hx_max
  have hy_not : y ∉ C_i := fun hyC ↦ hy_sft (subset_sftNbhd hε₀ hyC)
  have hex : ∃ m : ℕ, (Dynamics.oneSidedMarkovShift T)^[m] y ∈ C_i :=
    ⟨N₀, hy_shift.symm ▸ hx⟩
  let m := Nat.find hex
  have hm_mem : (Dynamics.oneSidedMarkovShift T)^[m] y ∈ C_i := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Function.iterate_zero_apply] at hm_mem
    exact hy_not hm_mem
  have hm_le : m ≤ N₀ := Nat.find_le (hy_shift.symm ▸ hx)
  refine ⟨N₀ - m, (Dynamics.oneSidedMarkovShift T)^[m] y,
    (Dynamics.oneSidedMarkovShift T)^[m - 1] y, by omega, hm_mem, ?_, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, show N₀ - m + m = N₀ by omega, hy_shift]
  · have hms : (m - 1).succ = m := by omega
    rw [← Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T) (m - 1) y, hms]
  · exact Nat.find_min hex (by omega : m - 1 < m)

private lemma real_exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - u := by linarith
  have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u)]
    exact inv_anti₀ hpos h1
  have hdiv : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [hpos.ne']; ring
  have hdiv_le : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

private lemma externalCost_eq_bot_of_univ
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    {C_j C_i : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_i : IsIrreducibleComponent T A C_i) (huniv : C_i = Set.univ) :
    externalCost T A C_j C_i = ⊥ := by
  obtain ⟨x₀, hx₀, rfl⟩ := hC_i
  rw [externalCost_def]
  have hx₀C : x₀ ∈ {y | aubryRel T A x₀ y} := aubryRel_refl_of_mem_aubrySet hx₀
  refine le_bot_iff.mp ((ciInf_le' _ x₀).trans ?_)
  rw [ciInf_pos hx₀C]
  refine ciSup_le' fun z ↦ ciSup_le' fun _ ↦ ciSup_le' fun hz ↦ ?_
  exfalso; apply hz; rw [huniv]; trivial

private lemma shift_iterate_mem_aubrySet'
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {z : Dynamics.OneSidedMarkovSpace T} (hz : z ∈ aubrySet T A) :
    ∀ r : ℕ, (Dynamics.oneSidedMarkovShift T)^[r] z ∈ aubrySet T A
  | 0 => hz
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact shift_mem_aubrySet hA hA_nonpos (shift_iterate_mem_aubrySet' hA hA_nonpos hz r)

/-- **Proposition `prop-minoprincipale`** (pressure-gap bound form, Section 3.2, lines 874–878):
if $\Omega_i$ has maximal entropy $h_i = h$, $\frac{1}{\beta_k} \log H_k \to V$ uniformly on $X$
along $\beta_k \to +\infty$, and $P(\beta_k A) - h \le e^{\beta_k \gamma}$ eventually, then
$S^{\mathrm{ext}}(j, i) + V(\Omega_j) \le \gamma + V(\Omega_i)$ for every irreducible component
$\Omega_j$. -/
theorem calibratedSubaction_ineq_of_pressure_le [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C_i C_j : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_i : IsIrreducibleComponent T A C_i) (hC_j : IsIrreducibleComponent T A C_j)
    (hC_i_ent : subshiftEntropy T C_i = Dynamics.groundStateEntropy T A)
    {β lam : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {H : ℕ → Dynamics.OneSidedMarkovSpace T → ℝ}
    {m ν : ℕ → Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : ℕ → Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : ∀ k : ℕ, Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (β k • A)
      (lam k) (H k) (m k) (ν k) (νHat k))
    {V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hV_cal : IsCalibratedSubaction T A V)
    (hV_unif : TendstoUniformly (fun k x ↦ (β k)⁻¹ * Real.log (H k x)) V atTop)
    {γ : ℝ}
    (hP_bd : ∀ᶠ k in atTop,
      Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A ≤
        Real.exp (β k * γ))
    {x_i x_j : Dynamics.OneSidedMarkovSpace T} (hx_i : x_i ∈ C_i) (hx_j : x_j ∈ C_j) :
    externalCost T A C_j C_i + (V x_j : WithBot ℝ) ≤ ((γ + V x_i : ℝ) : WithBot ℝ) := by
  classical
  cases hbot : externalCost T A C_j C_i with
  | bot => simp
  | coe s_ext =>
    let X := Dynamics.OneSidedMarkovSpace T
    let σ := Dynamics.oneSidedMarkovShift T
    have : Nonempty X := Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
    have hne_univ : C_i ≠ Set.univ := fun huniv ↦ by
      have hb := externalCost_eq_bot_of_univ hC_i huniv (C_j := C_j)
      rw [hb] at hbot; cases hbot
    have hC_i_closed := isClosed_irreducibleComponent hprim hA hA_nonpos hC_i
    have hC_i_sub : C_i ⊆ aubrySet T A := by
      obtain ⟨y₀, _, rfl⟩ := hC_i
      exact fun _ hy ↦ mem_aubrySet_right_of_aubryRel hA hA_nonpos hy
    have hx_j_aubry : x_j ∈ aubrySet T A := by
      obtain ⟨y₀, _, rfl⟩ := hC_j
      exact mem_aubrySet_right_of_aubryRel hA hA_nonpos hx_j
    obtain ⟨ν_inf, hν_mass, _, hν_ineq⟩ :=
      exists_limitMeasure_ineq hprim hA hA_nonpos hC_i
    obtain ⟨N₀, _, hclaim⟩ :=
      exists_escape_preimage_bound hprim hA hA_nonpos hC_i hne_univ
    let Ω_piece (k m : ℕ) : Set X :=
      {x : X | x ∈ C_i ∧ ∃ (w : Fin k → ι) (hw : Dynamics.IsOneSidedPrefix T k x w),
        let x' := Dynamics.oneSidedPrefixCons w x hw
        x' ∈ C_i ∧
        (∃ (a : ι) (ha : T a (x'.1 0)), Dynamics.oneSidedMarkovCons a x' ha ∉ C_i) ∧
        ∀ (a : ι) (ha : T a (x'.1 0)),
          Dynamics.oneSidedMarkovCons a x' ha ∉ C_i →
          Dynamics.oneSidedMarkovCons a x' ha ∉ sftNbhd C_i (1 / ((m : ℝ) + 1))}
    have hΩ_meas (k m : ℕ) : MeasurableSet (Ω_piece k m) := by
      have heq : Ω_piece k m = C_i ∩ ⋃ w : Fin k → ι,
          ({x : X | Dynamics.IsOneSidedPrefix T k x w} ∩
            (branchWordCons T k w) ⁻¹' C_i ∩
            (⋃ a : ι, {x : X | T a ((branchWordCons T k w x).1 0)} ∩
              (branchWordCons T 1 (fun _ ↦ a) ∘ branchWordCons T k w) ⁻¹' C_iᶜ) ∩
            (⋂ a : ι, {x : X | ¬ T a ((branchWordCons T k w x).1 0)} ∪
              (branchWordCons T 1 (fun _ ↦ a) ∘ branchWordCons T k w) ⁻¹' C_i ∪
              (branchWordCons T 1 (fun _ ↦ a) ∘ branchWordCons T k w) ⁻¹'
                (sftNbhd C_i (1 / ((m : ℝ) + 1)))ᶜ)) := by
        ext x
        simp only [Ω_piece, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
          Set.mem_iInter, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff,
          Function.comp_apply]
        constructor
        · rintro ⟨hxC, w, hw, hx'C, ⟨a₀, ha₀, hz₀⟩, hall⟩
          have hbr := branchWordCons_eq_oneSidedPrefixCons hw
          refine ⟨hxC, w, ⟨⟨⟨hw, hbr.symm ▸ hx'C⟩, a₀, hbr.symm ▸ ha₀, ?_⟩, fun a ↦ ?_⟩⟩
          · rw [hbr, branchWordCons_one _ _ _ ha₀]; exact hz₀
          · by_cases ha : T a ((branchWordCons T k w x).1 0)
            · have ha' : T a ((Dynamics.oneSidedPrefixCons w x hw).1 0) := hbr ▸ ha
              have hbr1 := branchWordCons_one T a (Dynamics.oneSidedPrefixCons w x hw) ha'
              by_cases hzC : Dynamics.oneSidedMarkovCons a
                  (Dynamics.oneSidedPrefixCons w x hw) ha' ∈ C_i
              · left; right; rw [hbr, hbr1]; exact hzC
              · right; rw [hbr, hbr1]; exact hall a ha' hzC
            · left; left; exact ha
        · rintro ⟨hxC, w, ⟨⟨hw, hx'C⟩, ⟨a₀, ha₀, hz₀⟩⟩, hall⟩
          have hbr := branchWordCons_eq_oneSidedPrefixCons hw
          have ha₀' : T a₀ ((Dynamics.oneSidedPrefixCons w x hw).1 0) := hbr ▸ ha₀
          have hz₀' : Dynamics.oneSidedMarkovCons a₀
              (Dynamics.oneSidedPrefixCons w x hw) ha₀' ∉ C_i := by
            rwa [← branchWordCons_one T a₀ _ ha₀', ← hbr]
          refine ⟨hxC, w, hw, hbr ▸ hx'C, ⟨a₀, ha₀', hz₀'⟩, fun a ha hzC ↦ ?_⟩
          have ha' : T a ((branchWordCons T k w x).1 0) := hbr.symm ▸ ha
          rcases hall a with (hna | hzC') | hz_out
          · exact absurd ha' hna
          · rw [hbr, branchWordCons_one T a _ ha] at hzC'; exact absurd hzC' hzC
          · rwa [hbr, branchWordCons_one T a _ ha] at hz_out
      rw [heq]
      refine hC_i_closed.measurableSet.inter (MeasurableSet.iUnion fun w ↦ ?_)
      refine (((isClopen_sftPrefix' T k w).1.measurableSet.inter
        (hC_i_closed.preimage (continuous_branchWordCons T k w)).measurableSet).inter
        (MeasurableSet.iUnion fun a ↦ ?_)).inter (MeasurableSet.iInter fun a ↦ ?_)
      · have hT_clopen : IsClopen {x : X | T a ((branchWordCons T k w x).1 0)} :=
          (isClopen_sftCoordPred T (T a)).preimage (continuous_branchWordCons T k w)
        exact hT_clopen.1.measurableSet.inter
          ((hC_i_closed.isOpen_compl.preimage
            ((continuous_branchWordCons T 1 (fun _ ↦ a)).comp
              (continuous_branchWordCons T k w))).measurableSet)
      · have hT_clopen : IsClopen {x : X | ¬ T a ((branchWordCons T k w x).1 0)} :=
          (isClopen_sftCoordPred T (fun b ↦ ¬ T a b)).preimage (continuous_branchWordCons T k w)
        have hcomp := (continuous_branchWordCons T 1 (fun _ ↦ a)).comp
          (continuous_branchWordCons T k w)
        exact (hT_clopen.1.measurableSet.union
          (hC_i_closed.preimage hcomp).measurableSet).union
          (((isClopen_sftNbhd C_i (by positivity)).compl.preimage hcomp).1.measurableSet)
    have hcov : C_i ⊆ ⋃ (p : Fin N₀ × ℕ), Ω_piece p.1.1 p.2 := by
      intro x hxC
      obtain ⟨k, x', z, hk, hx'C, hkx', hzx', hz_not⟩ := hclaim x hxC
      let w : Fin k → ι := fun j ↦ x'.1 j.1
      have hw : Dynamics.IsOneSidedPrefix T k x w :=
        ⟨fun j _ ↦ x'.2 j, fun _ ↦ by
          have h0 : x'.1 k = x.1 0 := by
            rw [← zero_add k, ← Dynamics.oneSidedMarkovShift_iterate_val_apply T k x' 0, hkx']
          have hst := x'.2 (k - 1)
          rwa [show k - 1 + 1 = k by omega, h0] at hst⟩
      have hx'_eq : Dynamics.oneSidedPrefixCons w x hw = x' := by
        ext j
        by_cases hj : j < k
        · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hj]
        · have hge : k ≤ j := Nat.not_lt.mp hj
          rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge, ← hkx',
            Dynamics.oneSidedMarkovShift_iterate_val_apply, Nat.sub_add_cancel hge]
      obtain ⟨hstep_z, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hzx'
      have hex_m (a : ι) : ∃ m : ℕ, ∀ (ha : T a (x'.1 0)),
          Dynamics.oneSidedMarkovCons a x' ha ∉ C_i →
          Dynamics.oneSidedMarkovCons a x' ha ∉ sftNbhd C_i (1 / ((m : ℝ) + 1)) := by
        by_cases h : ∃ (ha : T a (x'.1 0)), Dynamics.oneSidedMarkovCons a x' ha ∉ C_i
        · obtain ⟨ha, hzC⟩ := h
          obtain ⟨r, hball⟩ := exists_sftBall_pow_subset_of_isOpen hC_i_closed.isOpen_compl hzC
          obtain ⟨m, hm⟩ := exists_nat_gt ((2 : ℝ) ^ (r : ℤ))
          refine ⟨m, fun ha' _ ⟨y, hyC, hyd⟩ ↦ ?_⟩
          have hcon : Dynamics.oneSidedMarkovCons a x' ha' =
              Dynamics.oneSidedMarkovCons a x' ha := rfl
          have h1m : 1 / ((m : ℝ) + 1) < (2 : ℝ) ^ (-(r : ℤ)) := by
            rw [zpow_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
            linarith
          exact hball (hcon ▸ hyd.trans h1m) hyC
        · exact ⟨0, fun ha hzC ↦ absurd ⟨ha, hzC⟩ h⟩
      let m := Finset.univ.sup fun a : ι ↦ (hex_m a).choose
      have hnot_pre : ∃ ha : T (z.1 0) ((Dynamics.oneSidedPrefixCons w x hw).1 0),
          Dynamics.oneSidedMarkovCons (z.1 0) (Dynamics.oneSidedPrefixCons w x hw) ha ∉ C_i := by
        have heq_z : z = Dynamics.oneSidedMarkovCons (z.1 0)
            (Dynamics.oneSidedPrefixCons w x hw) (hx'_eq.symm ▸ hstep_z) := by
          ext j; cases j with
          | zero => rfl
          | succ r =>
            rw [Dynamics.oneSidedMarkovCons_val_succ, hx'_eq, ← hzx',
              Dynamics.oneSidedMarkovShift_val_apply]
        exact ⟨hx'_eq.symm ▸ hstep_z, fun hmem ↦ hz_not (heq_z ▸ hmem)⟩
      refine Set.mem_iUnion.mpr ⟨(⟨k, hk⟩, m), hxC, w, hw, hx'_eq.symm ▸ hx'C,
        ⟨z.1 0, hnot_pre⟩, fun a ha hzC ↦ ?_⟩
      have hle_m : (hex_m a).choose ≤ m :=
        Finset.le_sup (f := fun b : ι ↦ (hex_m b).choose) (Finset.mem_univ a)
      have hmono_eps : 1 / ((m : ℝ) + 1) ≤ 1 / (((hex_m a).choose : ℝ) + 1) := by
        gcongr
      intro hmem
      have ha' : T a (x'.1 0) := hx'_eq ▸ ha
      have hcon : Dynamics.oneSidedMarkovCons a (Dynamics.oneSidedPrefixCons w x hw) ha =
          Dynamics.oneSidedMarkovCons a x' ha' := by
        ext r; cases r with
        | zero => rfl
        | succ r =>
          rw [Dynamics.oneSidedMarkovCons_val_succ, Dynamics.oneSidedMarkovCons_val_succ, hx'_eq]
      rw [hcon] at hzC hmem
      exact (hex_m a).choose_spec ha' hzC (sftNbhd_mono Set.Subset.rfl hmono_eps hmem)
    have hpos_piece : ∃ p : Fin N₀ × ℕ, (ν_inf : Measure X) (Ω_piece p.1.1 p.2) ≠ 0 := by
      by_contra! hall
      have h0 : (ν_inf : Measure X) (⋃ (p : Fin N₀ × ℕ), Ω_piece p.1.1 p.2) = 0 :=
        measure_iUnion_null hall
      have h1 : (ν_inf : Measure X) C_i = 0 := measure_mono_null hcov h0
      rw [hν_mass] at h1; exact one_ne_zero h1
    obtain ⟨⟨⟨k₀, hk₀⟩, m₀⟩, hE_ne0⟩ := hpos_piece
    let E := Ω_piece k₀ m₀
    let N₁ := k₀ + 1
    let ε₁ : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hN₁_pos : 1 ≤ N₁ := by omega
    have hε₁_pos : 0 < ε₁ := by positivity
    have hE_meas : MeasurableSet E := hΩ_meas k₀ m₀
    have hE_pos : 0 < (ν_inf : Measure X).real E := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hE_ne0 (measure_ne_top _ _)
    have hineq := hν_ineq N₁ hN₁_pos ε₁ hε₁_pos
    have hgs_ne : (Dynamics.groundStateSet T A).Nonempty :=
      ⟨x_i, Dynamics.mem_groundStateSet_iff.mpr fun r ↦
        potential_eq_zero_of_mem_aubrySet hA hA_nonpos
          (shift_iterate_mem_aubrySet' hA hA_nonpos (hC_i_sub hx_i) r)⟩
    have hP_lim : Tendsto (fun t : ℝ ↦ Dynamics.sftTopologicalPressure T (t • A)) atTop
        (𝓝 (Dynamics.groundStateEntropy T A)) :=
      Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop (by norm_num) (by norm_num)
        hA hA_nonpos hgs_ne
    have hP_sub0 : Tendsto (fun k : ℕ ↦
        Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A)
        atTop (𝓝 0) := by
      simpa using (hP_lim.comp hβ).sub (tendsto_const_nhds (x := Dynamics.groundStateEntropy T A))
    have hP_ge : ∀ᶠ k in atTop,
        0 ≤ Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A :=
      (hβ.eventually (eventually_ge_atTop 0)).mono fun k hk0 ↦ sub_nonneg.mpr
        (Dynamics.groundStateEntropy_le_sftTopologicalPressure_smul (by norm_num) (by norm_num)
          hA hgs_ne hk0)
    have hP_half : ∀ᶠ k in atTop,
        (N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β k • A) -
          Dynamics.groundStateEntropy T A) ≤ 1 / 2 :=
      ((hP_sub0.const_mul (N₁ : ℝ)).eventually
        (gt_mem_nhds (by norm_num : (N₁ : ℝ) * 0 < 1 / 2))).mono fun _ h ↦ h.le
    have hβ_pos : ∀ᶠ k in atTop, 0 < β k := hβ.eventually (eventually_gt_atTop 0)
    have hV_const_i : ∀ x ∈ C_i, V x = V x_i := fun x hx ↦
      calibratedSubaction_const_on_irreducibleComponent hA hA_nonpos hV_cal hC_i hx hx_i
    have hν_ae_i : ∀ᵐ x ∂(ν_inf : Measure X), x ∈ C_i :=
      ae_iff.mpr (by
        change (ν_inf : Measure X) C_iᶜ = 0
        rw [prob_compl_eq_zero_iff hC_i_closed.measurableSet]
        exact hν_mass)
    have hE_lower (x : X) (hxE : x ∈ E) :
        ∃ z_x : X,
          (∃ (w' : Fin N₁ → ι) (hw' : Dynamics.IsOneSidedPrefix T N₁ x w'),
            Dynamics.oneSidedPrefixCons w' x hw' = z_x) ∧
          z_x ∉ sftNbhd C_i ε₁ ∧
          birkhoffSum σ A N₁ z_x = A z_x ∧
          s_ext + V x_j ≤ A z_x + V z_x := by
      obtain ⟨_, w, hw, hx'C, ⟨a₀, ha₀, hz₀⟩, hall⟩ := hxE
      let x' := Dynamics.oneSidedPrefixCons w x hw
      have hsup_ge : (s_ext : WithBot ℝ) ≤
          ⨆ (z : X) (_ : σ z = x') (_ : z ∉ C_i) (y ∈ C_j),
            manePotential T A y z + (A z : WithBot ℝ) := by
        rw [← hbot, externalCost_def]
        exact (ciInf_le' _ x').trans (by rw [ciInf_pos hx'C])
      let f : ι → WithBot ℝ := fun a ↦
        if h : ∃ ha : T a (x'.1 0), Dynamics.oneSidedMarkovCons a x' ha ∉ C_i then
          let z := Dynamics.oneSidedMarkovCons a x' h.choose
          manePotential T A x_j z + (A z : WithBot ℝ)
        else ⊥
      have hsup_le : (⨆ (z : X) (_ : σ z = x') (_ : z ∉ C_i) (y ∈ C_j),
            manePotential T A y z + (A z : WithBot ℝ)) ≤ ⨆ a : ι, f a := by
        refine ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ciSup_le' fun hzC ↦
          ciSup_le' fun y ↦ ciSup_le' fun hyC ↦ ?_
        obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
        have hex : ∃ ha : T (z.1 0) (x'.1 0), Dynamics.oneSidedMarkovCons (z.1 0) x' ha ∉ C_i :=
          ⟨hstep, by rwa [hz_eq]⟩
        have hf_eq : f (z.1 0) = manePotential T A x_j z + (A z : WithBot ℝ) := by
          dsimp [f]; rw [dite_eq_left hex]
          have hcons : Dynamics.oneSidedMarkovCons (z.1 0) x' hex.choose = z := by
            ext r; cases r with
            | zero => rfl
            | succ r =>
              rw [Dynamics.oneSidedMarkovCons_val_succ,
                ← Dynamics.oneSidedMarkovShift_val_apply T z r]
              exact congrArg (fun u : X ↦ u.1 r) hz.symm
          rw [hcons]
        have hrel_y : aubryRel T A y x_j := by
          obtain ⟨y₀, _, rfl⟩ := hC_j
          exact aubryRel_trans hA hA_nonpos (aubryRel_symm hyC) hx_j
        rw [manePotential_eq_of_aubryRel hA hA_nonpos hrel_y z, ← hf_eq]
        exact le_ciSup (Finite.bddAbove_range f) (z.1 0)
      obtain ⟨a_x, ha_x⟩ := Finite.exists_max f
      have hle_ax : (s_ext : WithBot ℝ) ≤ f a_x :=
        hsup_ge.trans (hsup_le.trans (ciSup_le' ha_x))
      have hex_ax : ∃ ha : T a_x (x'.1 0), Dynamics.oneSidedMarkovCons a_x x' ha ∉ C_i := by
        by_contra hno
        have hfx : f a_x = ⊥ := by dsimp [f]; exact dite_eq_right hno
        rw [hfx] at hle_ax; exact absurd hle_ax (by simp)
      let z_x := Dynamics.oneSidedMarkovCons a_x x' hex_ax.choose
      have hz_sft : z_x ∉ sftNbhd C_i ε₁ := hall a_x hex_ax.choose hex_ax.choose_spec
      have hmane_ne : manePotential T A x_j z_x ≠ ⊥ :=
        manePotential_ne_bot_of_mem_aubrySet hprim hA hA_nonpos hx_j_aubry z_x
      obtain ⟨r_m, hr_m⟩ := WithBot.ne_bot_iff_exists.mp hmane_ne
      have hle_coe : (s_ext : WithBot ℝ) ≤ ((r_m + A z_x : ℝ) : WithBot ℝ) := by
        dsimp [f] at hle_ax; rw [dite_eq_left hex_ax] at hle_ax
        rwa [← hr_m, ← WithBot.coe_add] at hle_ax
      have hs_le : s_ext ≤ r_m + A z_x := WithBot.coe_le_coe.mp hle_coe
      have hmane_v : V x_j + r_m ≤ V z_x := by
        have h := calibratedSubaction_add_manePotential_le hprim hA hA_nonpos hV_cal hx_j_aubry z_x
        rwa [show (manePotential T A x_j z_x).unbotD 0 = r_m by rw [← hr_m]; rfl] at h
      let w' : Fin N₁ → ι := Fin.cons a_x w
      have hw' : Dynamics.IsOneSidedPrefix T N₁ x w' := by
        refine ⟨fun r hr ↦ ?_, fun _ ↦ ?_⟩
        · cases r with
          | zero =>
            cases k₀ with
            | zero => omega
            | succ m =>
              change T a_x (w 0)
              have hx'0 : x'.1 0 = w 0 :=
                Dynamics.oneSidedPrefixCons_val_of_lt w x hw (Nat.succ_pos m)
              rw [← hx'0]; exact hex_ax.choose
          | succ r' =>
            change T (w ⟨r', by omega⟩) (w ⟨r' + 1, by omega⟩)
            exact hw.1 r' (by omega)
        · cases k₀ with
          | zero =>
            change T a_x (x.1 0)
            have hx'0 : x'.1 0 = x.1 0 := by
              dsimp [x']; rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ le_rfl]
            rw [← hx'0]; exact hex_ax.choose
          | succ m =>
            change T (w ⟨m, by omega⟩) (x.1 0)
            exact hw.2 (Nat.succ_pos m)
      have hz_cons : Dynamics.oneSidedPrefixCons w' x hw' = z_x := by
        ext r; cases r with
        | zero =>
          rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.succ_pos k₀)]
          rfl
        | succ r =>
          rw [Dynamics.oneSidedMarkovCons_val_succ]
          by_cases hr : r < k₀
          · rw [Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ (Nat.succ_lt_succ hr),
              Dynamics.oneSidedPrefixCons_val_of_lt _ _ _ hr]
            rfl
          · have hge : k₀ ≤ r := Nat.not_lt.mp hr
            rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ (Nat.succ_le_succ hge)]
            dsimp [x']
            rw [Dynamics.oneSidedPrefixCons_val_of_ge _ _ _ hge]
            exact congrArg x.1 (by omega)
      have hbirk_eq : birkhoffSum σ A N₁ z_x = A z_x := by
        rw [show N₁ = 1 + k₀ by omega, birkhoffSum_add_right_apply, birkhoffSum_one,
          Function.iterate_one, show σ z_x = x' from shift_oneSidedMarkovCons _ _ _]
        have hzero : birkhoffSum σ A k₀ x' = 0 := by
          rw [birkhoffSum]
          exact Finset.sum_eq_zero fun r _ ↦
            potential_eq_zero_of_mem_aubrySet hA hA_nonpos
              (shift_iterate_mem_aubrySet' hA hA_nonpos (hC_i_sub hx'C) r)
        linarith
      exact ⟨z_x, ⟨w', hw', hz_cons⟩, hz_sft, hbirk_eq, by linarith⟩
    suffices hgoal : ∀ δ : ℝ, 0 < δ → s_ext + V x_j - δ ≤ γ + V x_i + δ by
      refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have h := hgoal (ε / 2) (half_pos hε); linarith
    intro δ hδ
    have hV_ev : ∀ᶠ k in atTop, ∀ x : X, |(β k)⁻¹ * Real.log (H k x) - V x| < δ :=
      Metric.tendstoUniformly_iff.mp hV_unif δ hδ |>.mono fun k hk x ↦ by
        simpa [Real.dist_eq, abs_sub_comm] using hk x
    let c_lhs : ℝ := 2 * (N₁ : ℝ) * Real.exp ((N₁ : ℝ) * Dynamics.groundStateEntropy T A)
    have hc_lhs_pos : 0 < c_lhs := by positivity
    have hcmp_ev : ∀ᶠ k in atTop,
        (ν_inf : Measure X).real E * Real.exp (β k * (s_ext + V x_j - δ)) ≤
          c_lhs * Real.exp (β k * (γ + V x_i + δ)) := by
      filter_upwards [hP_bd, hP_ge, hP_half, hβ_pos, hV_ev] with k hkP hkP_ge hkP_half hkβ hkV
      have hH_lo (z : X) : Real.exp (β k * (V z - δ)) ≤ H k z := by
        have h1 : V z - δ ≤ (β k)⁻¹ * Real.log (H k z) := by linarith [(abs_lt.mp (hkV z)).1]
        have h2 := mul_le_mul_of_nonneg_left h1 hkβ.le
        rw [← mul_assoc, mul_inv_cancel₀ hkβ.ne', one_mul] at h2
        simpa [Real.exp_log ((hRG k).eigenfunc_pos z)] using Real.exp_le_exp.mpr h2
      have hH_hi (z : X) : H k z ≤ Real.exp (β k * (V z + δ)) := by
        have h1 : (β k)⁻¹ * Real.log (H k z) ≤ V z + δ := by linarith [(abs_lt.mp (hkV z)).2]
        have h2 := mul_le_mul_of_nonneg_left h1 hkβ.le
        rw [← mul_assoc, mul_inv_cancel₀ hkβ.ne', one_mul] at h2
        simpa [Real.exp_log ((hRG k).eigenfunc_pos z)] using Real.exp_le_exp.mpr h2
      have hLHS_le : (Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β k • A) -
            subshiftEntropy T C_i)) - 1) *
            Real.exp ((N₁ : ℝ) * subshiftEntropy T C_i) *
              ∫ x, H k x ∂(ν_inf : Measure X) ≤
          c_lhs * Real.exp (β k * (γ + V x_i + δ)) := by
        rw [hC_i_ent]
        have hexp_gap : Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β k • A) -
              Dynamics.groundStateEntropy T A)) - 1 ≤
            2 * (N₁ : ℝ) * Real.exp (β k * γ) :=
          (real_exp_sub_one_le_two_mul (mul_nonneg (Nat.cast_nonneg N₁) hkP_ge) hkP_half).trans
            (by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hkP (Nat.cast_nonneg N₁)) (by positivity))
        have hH_int_le : ∫ x, H k x ∂(ν_inf : Measure X) ≤ Real.exp (β k * (V x_i + δ)) := by
          have hcontH : Continuous (H k) :=
            (hRG k).isOneSidedHolder_eigenfunc.continuous (by norm_num)
          have h_ae : H k ≤ᵐ[(ν_inf : Measure X)] fun _ ↦ Real.exp (β k * (V x_i + δ)) :=
            hν_ae_i.mono fun x hx ↦ by rw [← hV_const_i x hx]; exact hH_hi x
          exact (integral_mono_ae
            (hcontH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) h_ae).trans_eq (by simp)
        have hH_int_nn : 0 ≤ ∫ x, H k x ∂(ν_inf : Measure X) :=
          integral_nonneg fun x ↦ ((hRG k).eigenfunc_pos x).le
        have hmul1 : (Real.exp ((N₁ : ℝ) * (Dynamics.sftTopologicalPressure T (β k • A) -
              Dynamics.groundStateEntropy T A)) - 1) *
              Real.exp ((N₁ : ℝ) * Dynamics.groundStateEntropy T A) ≤
            (2 * (N₁ : ℝ) * Real.exp (β k * γ)) *
              Real.exp ((N₁ : ℝ) * Dynamics.groundStateEntropy T A) :=
          mul_le_mul_of_nonneg_right hexp_gap (Real.exp_pos _).le
        have hmul2 := mul_le_mul hmul1 hH_int_le hH_int_nn (by positivity)
        refine hmul2.trans_eq ?_
        rw [show c_lhs * Real.exp (β k * (γ + V x_i + δ)) =
            (2 * (N₁ : ℝ) * Real.exp (β k * γ)) *
              Real.exp ((N₁ : ℝ) * Dynamics.groundStateEntropy T A) *
              Real.exp (β k * (V x_i + δ)) by
          dsimp [c_lhs]; rw [show β k * (γ + V x_i + δ) = β k * γ + β k * (V x_i + δ) by ring,
            Real.exp_add]; ring]
      let esc := escapePrefixSum T C_i N₁ ε₁ (β k) A (H k)
      have hesc_cont : Continuous esc := continuous_escapePrefixSum T C_i hε₁_pos A (H k)
        (hA.continuous (by norm_num))
        ((hRG k).isOneSidedHolder_eigenfunc.continuous (by norm_num)) (β k) N₁
      have hesc_nn (x : X) : 0 ≤ esc x :=
        escapePrefixSum_nonneg T C_i N₁ ε₁ (β k) A (H k)
          (fun y ↦ ((hRG k).eigenfunc_pos y).le) x
      have hRHS_ge : (ν_inf : Measure X).real E * Real.exp (β k * (s_ext + V x_j - δ)) ≤
          ∫ x, esc x ∂(ν_inf : Measure X) := by
        have hpt_E : ∀ x ∈ E, Real.exp (β k * (s_ext + V x_j - δ)) ≤ esc x := by
          intro x hxE
          obtain ⟨z_x, ⟨w', hw', hz_eq⟩, hz_sft, hbirk_z, hs_V⟩ := hE_lower x hxE
          have hterm_ge : Real.exp (β k * (s_ext + V x_j - δ)) ≤
              Real.exp (β k * birkhoffSum σ A N₁ z_x) * H k z_x := by
            have hexp_le : Real.exp (β k * (s_ext + V x_j - δ)) ≤
                Real.exp (β k * A z_x) * Real.exp (β k * (V z_x - δ)) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
                rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hkβ.le)
            refine hexp_le.trans ?_
            rw [hbirk_z]
            exact mul_le_mul_of_nonneg_left (hH_lo z_x) (Real.exp_pos _).le
          refine hterm_ge.trans ?_
          have hsingle := le_escapePrefixSum_of_prefix T C_i N₁ ε₁ (β k) A (H k)
            (fun y ↦ ((hRG k).eigenfunc_pos y).le) hw' (hz_eq.symm ▸ hz_sft)
          rwa [hz_eq] at hsingle
        have hint_E := setIntegral_ge_of_const_le_real hE_meas
          (measure_ne_top (ν_inf : Measure X) E)
          (fun x hxE ↦ hpt_E x hxE)
          (hesc_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn
        have hset_le : ∫ x in E, esc x ∂(ν_inf : Measure X) ≤ ∫ x, esc x ∂(ν_inf : Measure X) :=
          setIntegral_le_integral
            (hesc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall hesc_nn)
        have hint_E' : (ν_inf : Measure X).real E * Real.exp (β k * (s_ext + V x_j - δ)) ≤
            ∫ x in E, esc x ∂(ν_inf : Measure X) := by
          simpa [mul_comm] using hint_E
        exact hint_E'.trans hset_le
      have hlink := hineq (β k) (lam k) (H k) (m k) (ν k) (νHat k) (hRG k)
      exact hRHS_ge.trans (hlink.trans hLHS_le)
    have hlim_bd : ∀ᶠ k in atTop,
        s_ext + V x_j - δ ≤ (β k)⁻¹ * Real.log (c_lhs / (ν_inf : Measure X).real E) +
          (γ + V x_i + δ) := by
      filter_upwards [hcmp_ev, hβ_pos] with k hcmp hkβ
      have hdiv : Real.exp (β k * (s_ext + V x_j - δ)) ≤
          (c_lhs / (ν_inf : Measure X).real E) * Real.exp (β k * (γ + V x_i + δ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hE_pos]; linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_mul (div_pos hc_lhs_pos hE_pos).ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hkβ.le)
      rw [inv_mul_cancel_left₀ hkβ.ne', mul_add, inv_mul_cancel_left₀ hkβ.ne'] at hmul
      exact hmul
    have hlog_lim : Tendsto (fun k ↦ (β k)⁻¹ * Real.log (c_lhs / (ν_inf : Measure X).real E) +
        (γ + V x_i + δ)) atTop (𝓝 (γ + V x_i + δ)) := by
      have h0 : Tendsto (fun k ↦ (β k)⁻¹ * Real.log (c_lhs / (ν_inf : Measure X).real E))
          atTop (𝓝 0) := by
        simpa [div_eq_inv_mul, mul_comm] using
          (tendsto_const_nhds (x := Real.log (c_lhs / (ν_inf : Measure X).real E))).div_atTop hβ
      simpa using h0.add tendsto_const_nhds
    exact ge_of_tendsto hlog_lim hlim_bd

/-- **Proposition `prop-minoprincipale`** (sequential limit form, Section 3.2, lines 874–878):
given any sequence $\beta_k \to +\infty$ along which $\frac{1}{\beta_k} \log (P(\beta_k A) - h)
\to \gamma$ and $\frac{1}{\beta_k} \log H_{\beta_k A} \to V$ uniformly on $X$, every maximal-entropy
irreducible component $\Omega_i$ and every irreducible component $\Omega_j$ satisfy
$S^{\mathrm{ext}}(j, i) + V(\Omega_j) \le \gamma + V(\Omega_i)$. -/
theorem prop_minoprincipale [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {C_i C_j : Set (Dynamics.OneSidedMarkovSpace T)}
    (hC_i : IsIrreducibleComponent T A C_i) (hC_j : IsIrreducibleComponent T A C_j)
    (hC_i_ent : subshiftEntropy T C_i = Dynamics.groundStateEntropy T A)
    {β lam : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {H : ℕ → Dynamics.OneSidedMarkovSpace T → ℝ}
    {m ν : ℕ → Measure (Dynamics.OneSidedMarkovSpace T)}
    {νHat : ℕ → Measure (Dynamics.TwoSidedMarkovSpace T)}
    (hRG : ∀ k : ℕ, Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (β k • A)
      (lam k) (H k) (m k) (ν k) (νHat k))
    {V : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hV_cal : IsCalibratedSubaction T A V)
    (hV_unif : TendstoUniformly (fun k x ↦ (β k)⁻¹ * Real.log (H k x)) V atTop)
    {γ : ℝ}
    (hP_pos : ∀ᶠ k in atTop,
      0 < Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A)
    (hγ : Tendsto (fun k ↦
      (β k)⁻¹ * Real.log (Dynamics.sftTopologicalPressure T (β k • A) -
        Dynamics.groundStateEntropy T A)) atTop (𝓝 γ))
    {x_i x_j : Dynamics.OneSidedMarkovSpace T} (hx_i : x_i ∈ C_i) (hx_j : x_j ∈ C_j) :
    externalCost T A C_j C_i + (V x_j : WithBot ℝ) ≤ ((γ + V x_i : ℝ) : WithBot ℝ) := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      externalCost T A C_j C_i + (V x_j : WithBot ℝ) ≤ ((γ + ε + V x_i : ℝ) : WithBot ℝ) := by
    intro ε hε
    have hP_bd : ∀ᶠ k in atTop,
        Dynamics.sftTopologicalPressure T (β k • A) - Dynamics.groundStateEntropy T A ≤
          Real.exp (β k * (γ + ε)) := by
      filter_upwards [hP_pos, hβ.eventually (eventually_gt_atTop 0),
        hγ.eventually (gt_mem_nhds (by linarith : γ < γ + ε))] with k hk_pos hkβ hkγ
      have hmul : Real.log (Dynamics.sftTopologicalPressure T (β k • A) -
          Dynamics.groundStateEntropy T A) ≤ β k * (γ + ε) := by
        have h1 := mul_le_mul_of_nonneg_left hkγ.le hkβ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hkβ.ne', one_mul] at h1
      simpa [Real.exp_log hk_pos] using Real.exp_le_exp.mpr hmul
    exact calibratedSubaction_ineq_of_pressure_le hprim hA hA_nonpos hC_i hC_j hC_i_ent
      hβ hRG hV_cal hV_unif hP_bd hx_i hx_j
  cases hbot : externalCost T A C_j C_i with
  | bot => simp
  | coe s_ext =>
    refine WithBot.coe_le_coe.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have h := hstep ε hε; rw [hbot, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    linarith

end MainEstimateProp

end Papers.arxiv_2501_10932
