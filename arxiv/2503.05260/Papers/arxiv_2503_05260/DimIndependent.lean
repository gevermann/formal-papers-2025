module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05260.DimIndependentDefs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimensionality-Independent Guarantees (Corollary 2) and Joint Non-Vacuity Witnesses

Formalizes Corollary 2 (`cor:gen`, `main.tex:641-650`) of Ceccarello, Pietracaprina, Pucci, and
Visonà, *"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`), and proves an
unconditional joint non-vacuity witness inhabiting Theorem 1, Corollary 1, repaired Theorems 2–3,
and Corollary 2 on a concrete non-degenerate 2-color metric stream.

## Main results

* `dimIndep_rvFair_card_le`: `|RV_γ| ≤ 2 k (k + 1)` with zero dependence on doubling dimension.
* `dimIndep_valid_coreset`: for any valid guess `γ`, `rvFair` is a `4γ`-coreset (`IsCoreset`).
* `corollary_dim_independent_general`: general `α`-approximation variant of Corollary 2 giving
  ratio `9α + 4 + 4(1 + 2α)ε` and `O(k^2 log Δ / ε)` space/update and `O(k^2 log Δ / ε + T_A(k^2))`
  query time.
* `corollary_dim_independent`: **Corollary 2 (`cor:gen`)**, instantiating with `jonesFairCenter`
  (`α = 3`) for a `(31 + 28 ε)`-approximation in `O(k^2 log Δ / ε)` space and update time and
  `O(k^2 log Δ / ε + T_alg(4 k^2))` query time.
* `nonvacuity_main_theorems`: unconditional joint non-vacuity witness on a concrete 2-color
  real-line stream (`k = 2`, `cap = ![1, 1]`, `n = 4`, `t = 5`, `OPT > 0`, `D = 2`).
-/

public section

namespace Papers.arxiv_2503_05260

open Cslib.Algorithms.Lean.KCenter

/-! ### Cardinality and coreset guarantees for the dimensionality-independent variant -/

private lemma runGuess_av_suffix {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℕ) :
    ∀ u v, 1 ≤ u → u ≤ v → v ≤ s →
      psiAt d col cap n k 0 γ u = u → psiAt d col cap n k 0 γ v = v →
      u ∈ (runGuess d col cap n k 0 γ s).av → v ∈ (runGuess d col cap n k 0 γ s).av := by
  classical
  induction s with
  | zero => intro _ _ _ _ h0; omega
  | succ s ihs =>
    intro u v hu huv hvs hpu hpv hu_av
    have hinv_s := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ s
    have hinv_s1 := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ (s + 1)
    set st1 := (expireState n (s + 1) (runGuess d col cap n k 0 γ s)).1
    have hst3_av : (runGuess d col cap n k 0 γ (s + 1)).av =
        (updateValidationStep d k γ st1 (s + 1)).1.av := by
      rw [runGuess_succ]; exact (updateCoresetStep_preserves_val d col cap 0 γ _ (s + 1)).1
    rw [hst3_av] at hu_av ⊢
    by_cases hvs1 : v = s + 1
    · subst hvs1
      have hpsi_s1 := psiAt_succ d col cap n k 0 γ s
      by_cases hEV : (@Finset.filter ℕ (fun z ↦ d (s + 1) z ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) st1.av).Nonempty
      · obtain ⟨_, h2⟩ := updateValidationStep_of_nonempty d k γ st1 (s + 1) hEV
        have hmin_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hEV)).1
        have hmin_le : (Finset.min' _ hEV) ≤ s := by
          have hsub : st1.av ⊆ (runGuess d col cap n k 0 γ s).av.erase (expiredPoint n (s + 1)) :=
            (expireState_fields n (s + 1) (runGuess d col cap n k 0 γ s)).1.subset
          exact (mem_window_iff.mp (hinv_s.av_sub (Finset.erase_subset _ _ (hsub hmin_mem)))).2
        rw [hpsi_s1, h2] at hpv; omega
      · obtain ⟨h1', _⟩ := updateValidationStep_of_empty d k γ st1 (s + 1) hEV
        rw [h1']
        let stAdd : GuessState :=
          { st1 with
              av := insert (s + 1) st1.av
              rv := insert (s + 1) st1.rv
              repV := Function.update st1.repV (s + 1) (some (s + 1)) }
        have hcl := cleanupState_cases k stAdd
        dsimp only at hcl; rw [hcl]
        by_cases h2' : stAdd.av.card = k + 2
        · simp only [h2', ↓reduceDIte]
          have hne2 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
          have hne_s1 : s + 1 ≠ stAdd.av.min' hne2 := by
            intro hEq
            have hne1' : st1.av.Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have : stAdd.av.card = 1 := by
                change (insert (s + 1) st1.av).card = 1; simp [hemp]
              omega
            obtain ⟨z, hz⟩ := hne1'
            have hz_le : z ≤ s := by
              have hsub := (expireState_fields n (s + 1) (runGuess d col cap n k 0 γ s)).1
              exact (mem_window_iff.mp (hinv_s.av_sub (Finset.erase_subset _ _ (hsub ▸ hz)))).2
            have := Finset.min'_le stAdd.av z (Finset.mem_insert_of_mem hz); omega
          have hc1 : (stAdd.av.erase (stAdd.av.min' hne2)).card = k + 1 := by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2)]; omega
          simp only [hc1, ↓reduceDIte]
          exact Finset.mem_erase.mpr ⟨hne_s1, Finset.mem_insert_self _ _⟩
        · simp only [h2', ↓reduceDIte]
          split_ifs <;> exact Finset.mem_insert_self _ _
    · have hvs' : v ≤ s := by omega
      have hu_gt : expiredPoint n (s + 1) < u :=
        expiredPoint_lt_of_mem_window_succ (hinv_s1.av_sub (hst3_av.symm ▸ hu_av))
      by_cases hEV : (@Finset.filter ℕ (fun z ↦ d (s + 1) z ≤ 2 * γ)
          (fun _ ↦ Classical.propDecidable _) st1.av).Nonempty
      · obtain ⟨h1', _⟩ := updateValidationStep_of_nonempty d k γ st1 (s + 1) hEV
        rw [h1'] at hu_av ⊢
        have hu_old : u ∈ (runGuess d col cap n k 0 γ s).av :=
          Finset.erase_subset _ _ ((expireState_fields n (s + 1) _).1 ▸ hu_av)
        have hv_old := ihs u v hu huv hvs' hpu hpv hu_old
        exact (expireState_fields n (s + 1) _).1.symm ▸ Finset.mem_erase.mpr ⟨by omega, hv_old⟩
      · obtain ⟨h1', _⟩ := updateValidationStep_of_empty d k γ st1 (s + 1) hEV
        rw [h1'] at hu_av ⊢
        let stAdd : GuessState :=
          { st1 with
              av := insert (s + 1) st1.av
              rv := insert (s + 1) st1.rv
              repV := Function.update st1.repV (s + 1) (some (s + 1)) }
        have hcl := cleanupState_cases k stAdd
        dsimp only at hcl; rw [hcl] at hu_av ⊢
        by_cases h2' : stAdd.av.card = k + 2
        · simp only [h2', ↓reduceDIte] at hu_av ⊢
          have hne2 : stAdd.av.Nonempty := Finset.card_pos.mp (by omega)
          have hc1 : (stAdd.av.erase (stAdd.av.min' hne2)).card = k + 1 := by
            rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne2)]; omega
          simp only [hc1, ↓reduceDIte] at hu_av ⊢
          obtain ⟨hu_ne_min, hu_ins⟩ := Finset.mem_erase.mp hu_av
          have hu1 : u ∈ st1.av := (Finset.mem_insert.mp hu_ins).resolve_left (by omega)
          have hu_old : u ∈ (runGuess d col cap n k 0 γ s).av :=
            Finset.erase_subset _ _ ((expireState_fields n (s + 1) _).1 ▸ hu1)
          have hv_old := ihs u v hu huv hvs' hpu hpv hu_old
          have hv1 : v ∈ st1.av := (expireState_fields n (s + 1) _).1.symm ▸
            Finset.mem_erase.mpr ⟨by omega, hv_old⟩
          have hmin_le := Finset.min'_le stAdd.av u hu_ins
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_insert_of_mem hv1⟩
        · simp only [h2', ↓reduceDIte] at hu_av ⊢
          have hu_ins : u ∈ stAdd.av := by split_ifs at hu_av <;> exact hu_av
          have hu1 : u ∈ st1.av := (Finset.mem_insert.mp hu_ins).resolve_left (by omega)
          have hu_old : u ∈ (runGuess d col cap n k 0 γ s).av :=
            Finset.erase_subset _ _ ((expireState_fields n (s + 1) _).1 ▸ hu1)
          have hv_old := ihs u v hu huv hvs' hpu hpv hu_old
          have hv1 : v ∈ st1.av := (expireState_fields n (s + 1) _).1.symm ▸
            Finset.mem_erase.mpr ⟨by omega, hv_old⟩
          split_ifs <;> exact Finset.mem_insert_of_mem hv1

/-- Dimensionality-independent bound on color-stratified `v`-representatives:
`|RV_γ| ≤ 2 k (k + 1)` at every time `t` and every guess `γ ≥ 0`. -/
theorem dimIndep_rvFair_card_le {ι : Type*} [Fintype ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    let k := ∑ i : ι, cap i
    (runDimIndep d col cap n k γ t).rvFair.card ≤ 2 * k * (k + 1) := by
  classical
  intro k
  have hinv := runDimIndep_fair_inv hself hsymm col cap hcap hn k hγ t
  have hmatch := dimIndep_val_matches d col cap n k γ t
  have hinv_g := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ t
  set st := runDimIndep d col cap n k γ t
  set ψ := dimIndepPsiAt d col cap n k γ
  have hper_v : ∀ v ∈ st.rvFair.image ψ, (st.rvFair.filter fun x ↦ ψ x = v).card ≤ k := by
    intro v hv
    obtain ⟨x₀, hx₀f, rfl⟩ := Finset.mem_image.mp hv
    have hx₀W := hinv.rvFair_sub hx₀f
    have hsp := hinv_g.psi_spec x₀ (pos_of_mem_window hx₀W) (mem_window_iff.mp hx₀W).2
    have hpsi_eq : ψ x₀ = psiAt d col cap n k 0 γ x₀ :=
      hmatch.2.2.2 x₀ (pos_of_mem_window hx₀W) (mem_window_iff.mp hx₀W).2
    have hpart : (st.rvFair.filter fun x ↦ ψ x = ψ x₀) ⊆
        Finset.univ.biUnion fun i : ι ↦ dimIndepColorBucket d col cap n k γ st.rvFair (ψ x₀) i := by
      intro x hx
      obtain ⟨hxf, hxpsi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_biUnion.mpr
        ⟨col x, Finset.mem_univ _, mem_dimIndepColorBucket.mpr ⟨hxf, hxpsi, rfl⟩⟩
    refine ((Finset.card_le_card hpart).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    exact (hinv.rvFair_top_ki (ψ x₀) (hpsi_eq ▸ hsp.1)
      ((hpsi_eq ▸ hsp.2.1).trans (mem_window_iff.mp hx₀W).2) i).1
  let orphV : Finset ℕ := (st.rvFair.image ψ).filter fun v ↦ v ∉ st.av
  have hcov : st.rvFair ⊆ (st.rvFair.image ψ).biUnion fun v ↦ st.rvFair.filter fun x ↦ ψ x = v := by
    intro x hxf
    exact Finset.mem_biUnion.mpr ⟨ψ x, Finset.mem_image_of_mem ψ hxf, Finset.mem_filter.mpr ⟨hxf,
      rfl⟩⟩
  have hfair_le : st.rvFair.card ≤ (st.rvFair.image ψ).card * k := by
    have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h2 : ∑ v ∈ st.rvFair.image ψ, (st.rvFair.filter fun x ↦ ψ x = v).card ≤
        ∑ _v ∈ st.rvFair.image ψ, k := Finset.sum_le_sum hper_v
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact h1.trans h2
  have himg_le : (st.rvFair.image ψ).card ≤ st.av.card + orphV.card := by
    have hsub : st.rvFair.image ψ ⊆ st.av ∪ orphV := fun v hv ↦ by
      by_cases hvav : v ∈ st.av
      · exact Finset.mem_union_left _ hvav
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hvav⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have horph_le : orphV.card ≤ k + 1 := by
    by_cases hne : orphV.Nonempty
    · let uMin := orphV.min' hne
      let uMax := orphV.max' hne
      have huMin_mem : uMin ∈ orphV := Finset.min'_mem _ hne
      have huMax_mem : uMax ∈ orphV := Finset.max'_mem _ hne
      obtain ⟨x, hxf, hpsix⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huMin_mem).1
      have hxW : x ∈ window n t := hinv.rvFair_sub hxf
      have hx_pos : 1 ≤ x := pos_of_mem_window hxW
      have hx_le : x ≤ t := (mem_window_iff.mp hxW).2
      have hspec : ∀ w ∈ orphV, 1 ≤ w ∧ w ≤ t ∧ ψ w = w ∧
          psiAt d col cap n k 0 γ w = w ∧ w ∉ st.av := by
        intro w hw
        obtain ⟨himg, hnot⟩ := Finset.mem_filter.mp hw
        obtain ⟨y, hyf, rfl⟩ := Finset.mem_image.mp himg
        have hyW := hinv.rvFair_sub hyf
        have hyle := (mem_window_iff.mp hyW).2
        have hpy_eq := hmatch.2.2.2 y (pos_of_mem_window hyW) hyle
        have hs := hinv_g.psi_spec y (pos_of_mem_window hyW) hyle
        have hw1 : 1 ≤ ψ y := hpy_eq ▸ hs.1
        have hwle : ψ y ≤ t := (hpy_eq ▸ hs.2.1).trans hyle
        have hpg : psiAt d col cap n k 0 γ (ψ y) = ψ y := by rw [hpy_eq]; exact hs.2.2.2
        have hpv : ψ (ψ y) = ψ y := (hmatch.2.2.2 (ψ y) hw1 hwle).trans hpg
        exact ⟨hw1, hwle, hpv, hpg, hnot⟩
      have huMax_sp := hspec uMax huMax_mem
      have huMax_lt_x : uMax < x :=
        hinv.av_evict_lt_fair uMax huMax_sp.1 huMax_sp.2.1 huMax_sp.2.2.1 huMax_sp.2.2.2.2 x hxf
      have hpsi_x_eq : psiAt d col cap n k 0 γ x = uMin :=
        (hmatch.2.2.2 x hx_pos hx_le).symm.trans hpsix
      have huMin_av_x : uMin ∈ (runGuess d col cap n k 0 γ x).av := by
        cases x with
        | zero => omega
        | succ x' =>
          have hst3_av : (runGuess d col cap n k 0 γ (x' + 1)).av =
              (updateValidationStep d k γ
                (expireState n (x' + 1) (runGuess d col cap n k 0 γ x')).1 (x' + 1)).1.av := by
            rw [runGuess_succ]
            exact (updateCoresetStep_preserves_val d col cap 0 γ _ (x' + 1)).1
          have hpsi_s := psiAt_succ d col cap n k 0 γ x'
          rw [← hpsi_x_eq, hst3_av, hpsi_s]
          set st1 := (expireState n (x' + 1) (runGuess d col cap n k 0 γ x')).1
          by_cases hEV : (@Finset.filter ℕ (fun v ↦ d (x' + 1) v ≤ 2 * γ)
              (fun _ ↦ Classical.propDecidable _) st1.av).Nonempty
          · obtain ⟨h1, h2⟩ := updateValidationStep_of_nonempty d k γ st1 (x' + 1) hEV
            rw [h1, h2]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hEV)).1
          · obtain ⟨_, h2⟩ := updateValidationStep_of_empty d k γ st1 (x' + 1) hEV
            have hEq : uMin = x' + 1 := hpsi_x_eq.symm.trans (hpsi_s.trans h2)
            have hle_u := Finset.min'_le _ uMax huMax_mem
            omega
      have hsub_x : orphV ⊆ (runGuess d col cap n k 0 γ x).av := by
        intro w hw
        have hw_sp := hspec w hw
        have huMin_sp := hspec uMin huMin_mem
        have h1 : uMin ≤ w := Finset.min'_le _ w hw
        have h2 : w ≤ uMax := Finset.le_max' _ w hw
        exact runGuess_av_suffix hself hsymm col cap hcap hn k hγ x uMin w
          huMin_sp.1 h1 (by omega) huMin_sp.2.2.2.1 hw_sp.2.2.2.1 huMin_av_x
      have hinv_x := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ x
      exact (Finset.card_le_card hsub_x).trans hinv_x.av_card_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hav_le : st.av.card ≤ k + 1 := hmatch.1.symm ▸ hinv_g.av_card_le
  have h1 : st.rvFair.card ≤ (st.av.card + orphV.card) * k :=
    hfair_le.trans (Nat.mul_le_mul_right k himg_le)
  have h2 : st.av.card + orphV.card ≤ 2 * (k + 1) := by omega
  calc
    st.rvFair.card ≤ (st.av.card + orphV.card) * k := h1
    _ ≤ (2 * (k + 1)) * k := Nat.mul_le_mul_right k h2
    _ = 2 * k * (k + 1) := by ring

/-- For any valid guess `γ` (`|av| ≤ k`), `rvFair` satisfies the coreset conditions `(C1)` and
`(C2)` of Lemma 2 with radius parameter `R = 4γ` (corresponding to `δ = 4`). -/
theorem dimIndep_valid_coreset {ι : Type*} [Fintype ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hvalid : (runDimIndep d col cap n (∑ i : ι, cap i) γ t).av.card ≤ ∑ i : ι, cap i) :
    IsCoreset d (window n t) (runDimIndep d col cap n (∑ i : ι, cap i) γ t).rvFair
      col cap (4 * γ) := by
  classical
  set k := ∑ i : ι, cap i
  have hinv := runDimIndep_fair_inv hself hsymm col cap hcap hn k hγ t
  have hmatch := dimIndep_val_matches d col cap n k γ t
  have hinv_g := runGuess_invariant hself hsymm col cap hcap hn k le_rfl hγ t
  set st := runDimIndep d col cap n k γ t
  set ψ := dimIndepPsiAt d col cap n k γ
  have hc2 : ∀ X : Finset ℕ, IsFairSolution (window n t) col cap X →
      ∃ π : ℕ → ℕ, Set.InjOn π (X : Set ℕ) ∧ (∀ x ∈ X, π x ∈ st.rvFair) ∧
        (∀ x ∈ X, d x (π x) ≤ 4 * γ) ∧
        (∀ S : Finset ℕ, (∀ y, y ∈ S ↔ ∃ x ∈ X, π x = y) →
          IsFairSolution st.rvFair col cap S) := by
    intro X hX
    rw [isFairSolution_iff] at hX
    have hcard_le : ∀ v i,
        (X.filter fun x ↦ ψ x = v ∧ col x = i).card ≤
          (dimIndepColorBucket d col cap n k γ st.rvFair v i).card := by
      intro v i
      by_cases hne : (X.filter fun x ↦ ψ x = v ∧ col x = i).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        obtain ⟨hx₀X, hx₀v, _⟩ := Finset.mem_filter.mp hx₀
        have hx₀W := hX.1 hx₀X
        have hsp := hinv_g.psi_spec x₀ (pos_of_mem_window hx₀W) (mem_window_iff.mp hx₀W).2
        have hpeq := hmatch.2.2.2 x₀ (pos_of_mem_window hx₀W) (mem_window_iff.mp hx₀W).2
        have hv1 : 1 ≤ v := hx₀v ▸ hpeq ▸ hsp.1
        have hvt : v ≤ t := (hx₀v ▸ hpeq ▸ hsp.2.1).trans (mem_window_iff.mp hx₀W).2
        obtain ⟨_, _, hmax⟩ := hinv.rvFair_top_ki v hv1 hvt i
        by_cases hlt : (dimIndepColorBucket d col cap n k γ st.rvFair v i).card < cap i
        · refine Finset.card_le_card fun x hx ↦ ?_
          obtain ⟨hxX, hxv, hxi⟩ := Finset.mem_filter.mp hx
          exact mem_dimIndepColorBucket.mpr
            ⟨hmax hlt x (dimRelevant_iff.mpr ⟨hX.1 hxX, Or.inl hvalid⟩) hxv hxi, hxv, hxi⟩
        · have hle_X : (X.filter fun x ↦ ψ x = v ∧ col x = i).card ≤ cap i :=
            (Finset.card_le_card fun x hx ↦
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
                (Finset.mem_filter.mp hx).2.2⟩).trans (hX.2 i)
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hex_emb : ∀ v i, Nonempty ({x // x ∈ X.filter fun x ↦ ψ x = v ∧ col x = i} ↪
        {y // y ∈ dimIndepColorBucket d col cap n k γ st.rvFair v i}) := fun v i ↦
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcard_le v i)
    let emb : ∀ v i, {x // x ∈ X.filter fun x ↦ ψ x = v ∧ col x = i} ↪
        {y // y ∈ dimIndepColorBucket d col cap n k γ st.rvFair v i} :=
      fun v i ↦ Classical.choice (hex_emb v i)
    let π : ℕ → ℕ := fun x ↦
      if hx : x ∈ X then
        (emb (ψ x) (col x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩).1
      else x
    have hπ_mem : ∀ x ∈ X, π x ∈ st.rvFair ∧ ψ (π x) = ψ x ∧ col (π x) = col x := by
      intro x hx
      simp only [π, hx, ↓reduceDIte]
      exact mem_dimIndepColorBucket.mp
        (emb (ψ x) (col x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩).2
    have hπ_inj : Set.InjOn π (X : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hx₁' : x₁ ∈ X := hx₁
      have hx₂' : x₂ ∈ X := hx₂
      have hm₁ := hπ_mem x₁ hx₁'
      have hm₂ := hπ_mem x₂ hx₂'
      have hψeq : ψ x₁ = ψ x₂ := hm₁.2.1.symm.trans (hEq ▸ hm₂.2.1)
      have hcoleq : col x₁ = col x₂ := hm₁.2.2.symm.trans (hEq ▸ hm₂.2.2)
      have hsubEq : ∀ (v₁ v₂ : ℕ) (i₁ i₂ : ι), v₁ = v₂ → i₁ = i₂ →
          ∀ (u₁ : {x // x ∈ X.filter fun x ↦ ψ x = v₁ ∧ col x = i₁})
            (u₂ : {x // x ∈ X.filter fun x ↦ ψ x = v₂ ∧ col x = i₂}),
            (emb v₁ i₁ u₁).1 = (emb v₂ i₂ u₂).1 → u₁.1 = u₂.1 := by
        rintro v _ i _ rfl rfl u₁ u₂ h
        exact congrArg Subtype.val ((emb v i).injective (Subtype.ext h))
      simp only [π, hx₁', hx₂', ↓reduceDIte] at hEq
      exact hsubEq (ψ x₁) (ψ x₂) (col x₁) (col x₂) hψeq hcoleq
        ⟨x₁, Finset.mem_filter.mpr ⟨hx₁', rfl, rfl⟩⟩
        ⟨x₂, Finset.mem_filter.mpr ⟨hx₂', rfl, rfl⟩⟩ hEq
    refine ⟨π, hπ_inj, fun x hx ↦ (hπ_mem x hx).1, fun x hx ↦ ?_, fun S hS ↦ ?_⟩
    · have hxW := hX.1 hx
      have hπF := (hπ_mem x hx).1
      have hπW := hinv.rvFair_sub hπF
      have hpx1 := hmatch.2.2.2 x (pos_of_mem_window hxW) (mem_window_iff.mp hxW).2
      have hpx2 := hmatch.2.2.2 (π x) (pos_of_mem_window hπW) (mem_window_iff.mp hπW).2
      have hd1 : d x (ψ x) ≤ 2 * γ :=
        hpx1.symm ▸ (hinv_g.psi_spec x (pos_of_mem_window hxW) (mem_window_iff.mp hxW).2).2.2.1
      have hd2 : d (π x) (ψ (π x)) ≤ 2 * γ :=
        hpx2.symm ▸ (hinv_g.psi_spec (π x) (pos_of_mem_window hπW) (mem_window_iff.mp hπW).2).2.2.1
      have htri' : d x (π x) ≤ d x (ψ x) + d (ψ x) (π x) := htri _ _ _
      have hcomm : d (ψ x) (π x) = d (π x) (ψ (π x)) := by rw [(hπ_mem x hx).2.1, hsymm]
      linarith
    · rw [isFairSolution_iff]
      have hSeq : S = X.image π := by ext y; rw [hS, Finset.mem_image]
      rw [hSeq]
      refine ⟨fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hπ_mem x hx).1,
        fun i ↦ ?_⟩
      have hsub : ((X.image π).filter fun y ↦ col y = i) ⊆
          (X.filter fun x ↦ col x = i).image π := by
        intro y hy
        obtain ⟨hyImg, hyCol⟩ := Finset.mem_filter.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyImg
        exact Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hx, (hπ_mem x hx).2.2.symm.trans hyCol⟩, rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hX.2 i)
  refine ⟨hinv.rvFair_sub, fun p hpW ↦ ?_, hc2⟩
  have hsing : IsFairSolution (window n t) col cap {p} := by
    rw [isFairSolution_iff]
    refine ⟨Finset.singleton_subset_iff.mpr hpW, fun i ↦ ?_⟩
    exact (Finset.card_filter_le _ _).trans (by have := hcap i; simp; omega)
  obtain ⟨π, _, hπQ, hπd, _⟩ := hc2 {p} hsing
  exact ⟨π p, hπQ p (Finset.mem_singleton_self p), hπd p (Finset.mem_singleton_self p)⟩

/-! ### Corollary 2 (`cor:gen`) -/

/-- **Corollary 2 (`cor:gen`, general `α`-approximate sequential algorithm)**: for any
`α`-approximate fair center algorithm `alg` (`0 ≤ α`), accuracy `ε ∈ (0, 1)`, `β = ε`, and any
monotone running-time bound `T_alg`, the modified dimensionality-independent procedures yield
simultaneously:
1. a feasible fair center solution for `W_t` of radius at most `(9α + 4 + 4(1 + 2α)ε) * OPT_{W_t}`,
2. working memory at most `10 k^2 (2 log (dmax / dmin) / ε + 3)` (independent of doubling dim),
3. update time at most `46 k^2 (2 log (dmax / dmin) / ε + 3)` (independent of doubling dim),
4. query time at most `9 k^2 (2 log (dmax / dmin) / ε + 3) + T_alg (4 k^2)`. -/
theorem corollary_dim_independent_general {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hnonneg : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {dmin dmax ε α : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α)
    (hDistMax : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v ≤ dmax)
    (hDistMin : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 ∨ dmin ≤ d u v)
    (hPosOrInj : 0 < optFairRadiusReal d (window n t) col cap ∨
      ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 → u = v)
    {alg : Finset ℕ → Finset ℕ} (halg : IsApproxFairCenterAlg d col cap α alg)
    {T_alg : ℕ → ℕ} (hTmono : Monotone T_alg) :
    let k := ∑ i : ι, cap i
    let stOf : ℤ → DimIndepState := fun i ↦ runDimIndep d col cap n k (guessVal ε i) t
    let sol := queryDimIndepSolution d k dmin dmax ε stOf alg
    IsFairSolution (window n t) col cap sol ∧
      clusterRadius d (window n t) sol ≤
        (((9 * α + 4 + 4 * (1 + 2 * α) * ε) *
          optFairRadiusReal d (window n t) col cap : ℝ) : WithTop ℝ) ∧
      (totalDimIndepMemory d col cap n k dmin dmax ε t : ℝ) ≤
        10 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) ∧
      (totalDimIndepUpdateCost d col cap n k dmin dmax ε t : ℝ) ≤
        46 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) ∧
      (queryDimIndepTotalCost d k dmin dmax ε stOf T_alg : ℝ) ≤
        9 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) + (T_alg (4 * k ^ 2) : ℝ) := by
  classical
  intro k stOf sol
  have hk_pos : 1 ≤ k := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hle : cap i0 ≤ ∑ i : ι, cap i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
    have := hcap i0; omega
  have hWne : (window n t).Nonempty := window_nonempty hn ht
  have hlog_card : ((guessExponents dmin dmax ε).card : ℝ) ≤
      2 * Real.log (dmax / dmin) / ε + 3 := by
    have hc := card_guessExponents_le hdmin hdle hε0
    have hhalf := half_le_log_one_add hε0 hε1
    have hlogΔ : 0 ≤ Real.log (dmax / dmin) := Real.log_nonneg ((one_le_div hdmin).mpr hdle)
    have hdiv : Real.log (dmax / dmin) / Real.log (1 + ε) ≤
        Real.log (dmax / dmin) / (ε / 2) :=
      div_le_div_of_nonneg_left hlogΔ (by positivity) hhalf
    have heq : Real.log (dmax / dmin) / (ε / 2) = 2 * Real.log (dmax / dmin) / ε := by field_simp
    linarith
  have hmem_le : ∀ s : ℕ, ∀ γ : ℝ, 0 ≤ γ →
      (runDimIndep d col cap n k γ s).memSize ≤ 10 * k ^ 2 := by
    intro s γ hγ
    have hm := dimIndep_val_matches d col cap n k γ s
    have hf1 := fact_validation_sizes hself hsymm col cap hcap hn k le_rfl hγ s
    have hrf := dimIndep_rvFair_card_le hself hsymm col cap hcap hn hγ s
    rw [DimIndepState.memSize_eq_card_sum, hm.1, hm.2.1]
    have h1 : (runGuess d col cap n k 0 γ s).av.card ≤ k + 1 := hf1.1
    have h2 : (runGuess d col cap n k 0 γ s).rv.card ≤ 2 * (k + 1) := hf1.2
    have h3 : (runDimIndep d col cap n k γ s).rvFair.card ≤ 2 * k * (k + 1) := hrf
    nlinarith
  have hSpace : (totalDimIndepMemory d col cap n k dmin dmax ε t : ℝ) ≤
      10 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) := by
    rw [totalDimIndepMemory_eq_sum]
    push_cast
    have h1 : ∑ i ∈ guessExponents dmin dmax ε,
        ((runDimIndep d col cap n k (guessVal ε i) t).memSize : ℝ) ≤
        ∑ _i ∈ guessExponents dmin dmax ε, (10 * (k : ℝ) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        exact_mod_cast hmem_le t (guessVal ε i) (guessVal_pos hε0 i).le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hlog_card (by positivity : (0 : ℝ) ≤ 10 * (k : ℝ) ^ 2)
    linarith
  have hUpdate : (totalDimIndepUpdateCost d col cap n k dmin dmax ε t : ℝ) ≤
      46 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) := by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [totalDimIndepUpdateCost_eq_sum]
    push_cast
    have h1 : ∑ i ∈ guessExponents dmin dmax ε,
        (dimIndepUpdateCostAt d col cap n k (guessVal ε i) (t' + 1) : ℝ) ≤
        ∑ _i ∈ guessExponents dmin dmax ε, (46 * (k : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hinv := runDimIndep_fair_inv hself hsymm col cap hcap hn k (guessVal_pos hε0 i).le t'
      have hsub : ∀ v ∈ (runDimIndep d col cap n k (guessVal ε i) t').av,
          (runDimIndep d col cap n k (guessVal ε i) t').repsV v ⊆
            (runDimIndep d col cap n k (guessVal ε i) t').rvFair := fun v hv x hx ↦
        ((hinv.repsV_eq v hv x).mp hx).1
      have hstep := dimIndep_stepCost_le d col cap n k (guessVal ε i)
        (runDimIndep d col cap n k (guessVal ε i) t') (t' + 1) hsub
      have hm := hmem_le t' (guessVal ε i) (guessVal_pos hε0 i).le
      have h46 : dimIndepUpdateCostAt d col cap n k (guessVal ε i) (t' + 1) ≤ 46 * k ^ 2 := by
        rw [dimIndepUpdateCostAt_succ]; nlinarith
      exact_mod_cast h46
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hlog_card (by positivity : (0 : ℝ) ≤ 46 * (k : ℝ) ^ 2)
    linarith
  set exps := (guessExponents dmin dmax ε).sort (· ≤ ·)
  set gStOf : ℤ → GuessState := fun i ↦ runGuess d col cap n k 0 (guessVal ε i) t
  have hQueryCost : (queryDimIndepTotalCost d k dmin dmax ε stOf T_alg : ℝ) ≤
      9 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) + (T_alg (4 * k ^ 2) : ℝ) := by
    have hsel_le : (queryDimIndepSelectExp d k ε stOf exps).2 ≤
        (guessExponents dmin dmax ε).card * (9 * k ^ 2) := by
      have hM : ∀ i ∈ exps, (stOf i).rvLatest.card ≤ 2 * (k + 1) := fun i _ ↦ by
        rw [(dimIndep_val_matches d col cap n k (guessVal ε i) t).2.1]
        exact (fact_validation_sizes hself hsymm col cap hcap hn k le_rfl
          (guessVal_pos hε0 i).le t).2
      have h1 := queryDimIndepSelectExp_cost_le (d := d) (k := k) (ε := ε) hM
      rw [Finset.length_sort] at h1
      have h2 : 1 + 2 * (k + 1) * (k + 1) ≤ 9 * k ^ 2 := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left _ h2)
    have hsel_real : ((queryDimIndepSelectExp d k ε stOf exps).2 : ℝ) ≤
        9 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) := by
      have h1 : ((queryDimIndepSelectExp d k ε stOf exps).2 : ℝ) ≤
          ((guessExponents dmin dmax ε).card : ℝ) * (9 * (k : ℝ) ^ 2) := by exact_mod_cast hsel_le
      have h2 := mul_le_mul_of_nonneg_right hlog_card (by positivity : (0 : ℝ) ≤ 9 * (k : ℝ) ^ 2)
      linarith
    cases hres : (queryDimIndepSelectExp d k ε stOf exps).1 with
    | none =>
      rw [queryDimIndepTotalCost_eq_of_none hres]
      have hT0 : (0 : ℝ) ≤ T_alg (4 * k ^ 2) := Nat.cast_nonneg _
      linarith
    | some iHat =>
      rw [queryDimIndepTotalCost_eq_of_select hres]
      push_cast
      have hrf := dimIndep_rvFair_card_le hself hsymm col cap hcap hn (guessVal_pos hε0 iHat).le t
      change (stOf iHat).rvFair.card ≤ 2 * k * (k + 1) at hrf
      have hrf4 : (stOf iHat).rvFair.card ≤ 4 * k ^ 2 := by nlinarith
      have hTle : (T_alg (stOf iHat).rvFair.card : ℝ) ≤ (T_alg (4 * k ^ 2) : ℝ) := by
        exact_mod_cast hTmono hrf4
      linarith
  have hmax_mem : maxExp dmax ε ∈ exps :=
    (Finset.mem_sort _).mpr (mem_guessExponents_iff.mpr ⟨minExp_le_maxExp hdmin hdle hε0, le_rfl⟩)
  have hmax_pass : guessPassesQuery d k ε gStOf (maxExp dmax ε) := by
    have hdmax_pos : 0 < dmax := lt_of_lt_of_le hdmin hdle
    have hγmax : dmax ≤ guessVal ε (maxExp dmax ε) := le_guessVal_maxExp hdmax_pos hε0
    have hinv_m := runGuess_invariant hself hsymm col cap hcap hn k le_rfl
      (guessVal_pos hε0 (maxExp dmax ε)).le t
    have hav_le1 : (gStOf (maxExp dmax ε)).av.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      have h1 := hinv_m.av_pairwise u hu v hv huv
      have h2 := hDistMax u (hinv_m.av_sub hu) v (hinv_m.av_sub hv)
      linarith
    have hC_le1 : (queryGreedyCluster d k (guessVal ε (maxExp dmax ε))
        ((gStOf (maxExp dmax ε)).rv.sort (· ≤ ·)) ∅).1.card ≤ 1 :=
      queryGreedyCluster_card_le_one hsymm fun u hu v hv ↦ by
        have h1 := hDistMax u (hinv_m.rv_sub ((Finset.mem_sort _).mp hu))
          v (hinv_m.rv_sub ((Finset.mem_sort _).mp hv))
        linarith
    exact guessPassesQuery_iff.mpr ⟨hav_le1.trans hk_pos, hC_le1.trans hk_pos⟩
  obtain ⟨iHat, hiHat_mem, hsel_some, hpass_g, hmin_g⟩ :=
    queryDimIndepSelectExp_spec d col cap n k ε t ⟨maxExp dmax ε, hmax_mem, hmax_pass⟩
  have hsol_eq : sol = alg (stOf iHat).rvFair := queryDimIndepSolution_eq_of_select hsel_some
  have hiHat_ge : minExp dmin ε ≤ iHat :=
    (mem_guessExponents_iff.mp ((Finset.mem_sort _).mp hiHat_mem)).1
  have hiHat_le : iHat ≤ maxExp dmax ε :=
    (mem_guessExponents_iff.mp ((Finset.mem_sort _).mp hiHat_mem)).2
  have hm_iHat := dimIndep_val_matches d col cap n k (guessVal ε iHat) t
  have hvalid_iHat : (stOf iHat).av.card ≤ k := hm_iHat.1.symm ▸ (guessPassesQuery_iff.mp hpass_g).1
  have hcoreset := dimIndep_valid_coreset hself hsymm htri col cap hcap hn
    (guessVal_pos hε0 iHat).le hvalid_iHat
  have hrvFair_ne : (stOf iHat).rvFair.Nonempty := by
    obtain ⟨q, hq, _⟩ := hcoreset.c1 t (self_mem_window hn ht)
    exact ⟨q, hq⟩
  have hSolFeas : IsFairSolution (window n t) col cap sol := by
    rw [hsol_eq]
    have hQ := (halg.apply hrvFair_ne).1
    rw [isFairSolution_iff] at hQ ⊢
    exact ⟨hQ.1.trans hcoreset.subset, hQ.2⟩
  refine ⟨hSolFeas, ?_, hSpace, hUpdate, hQueryCost⟩
  rw [hsol_eq]
  rcases eq_or_lt_of_le (optFairRadiusReal_nonneg hnonneg hWne hcap) with hOpt0 | hOpt_pos
  · have hOpt0' : optFairRadiusReal d (window n t) col cap = 0 := hOpt0.symm
    have hInj : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 → u = v :=
      hPosOrInj.resolve_left (by linarith)
    obtain ⟨C, hC, _, hCrad⟩ := exists_optFairSolution_real (d := d) (col := col) hWne hcap
    rw [hOpt0'] at hCrad
    have hWC : window n t ⊆ C := by
      intro x hx
      obtain ⟨c, hcC, hxc⟩ := (clusterRadius_le_coe_iff hWne).mp hCrad.le x hx
      have h0 : d x c = 0 := le_antisymm hxc (hnonneg x c)
      exact (hInj x hx c ((isFairSolution_iff.mp hC).1 hcC) h0) ▸ hcC
    have hW_fair : IsFairSolution (window n t) col cap (window n t) :=
      (Finset.Subset.antisymm (isFairSolution_iff.mp hC).1 hWC) ▸ hC
    have hW_card_i : ∀ i, ((window n t).filter fun x ↦ col x = i).card ≤ cap i :=
      (isFairSolution_iff.mp hW_fair).2
    have hrvFair_eq_W : (stOf iHat).rvFair = window n t := by
      refine Finset.Subset.antisymm hcoreset.subset fun y hyW ↦ ?_
      have hinv := runDimIndep_fair_inv hself hsymm col cap hcap hn k (guessVal_pos hε0 iHat).le t
      have hinv_g := runGuess_invariant hself hsymm col cap hcap hn k le_rfl
        (guessVal_pos hε0 iHat).le t
      set ψ := dimIndepPsiAt d col cap n k (guessVal ε iHat)
      have hpeq := hm_iHat.2.2.2 y (pos_of_mem_window hyW) (mem_window_iff.mp hyW).2
      have hsp := hinv_g.psi_spec y (pos_of_mem_window hyW) (mem_window_iff.mp hyW).2
      have hv1 : 1 ≤ ψ y := hpeq ▸ hsp.1
      have hvt : ψ y ≤ t := (hpeq ▸ hsp.2.1).trans (mem_window_iff.mp hyW).2
      obtain ⟨_, _, hmax⟩ := hinv.rvFair_top_ki (ψ y) hv1 hvt (col y)
      by_cases hlt :
          (dimIndepColorBucket d col cap n k (guessVal ε iHat) (stOf iHat).rvFair (ψ y)
            (col y)).card < cap (col y)
      · exact hmax hlt y (dimRelevant_iff.mpr ⟨hyW, Or.inl hvalid_iHat⟩) rfl rfl
      · have hsub : dimIndepColorBucket d col cap n k (guessVal ε iHat) (stOf iHat).rvFair (ψ y)
              (col y) ⊆ ((window n t).filter fun x ↦ col x = col y) := fun x hx ↦
          Finset.mem_filter.mpr ⟨hcoreset.subset (mem_dimIndepColorBucket.mp hx).1,
            (mem_dimIndepColorBucket.mp hx).2.2⟩
        have hEq := Finset.eq_of_subset_of_card_le hsub (by have := hW_card_i (col y); omega)
        have : y ∈ dimIndepColorBucket d col cap n k (guessVal ε iHat) (stOf iHat).rvFair (ψ y)
            (col y) := hEq.symm ▸ Finset.mem_filter.mpr ⟨hyW, rfl⟩
        exact (mem_dimIndepColorBucket.mp this).1
    rw [hrvFair_eq_W, hOpt0', mul_zero]
    have hAlg := (halg.apply hWne).2
    rw [hOpt0', mul_zero] at hAlg
    exact hAlg
  · -- `0 < OPT_{W_t}`: show `γHat ≤ (1 + ε) * OPT_{W_t}` and apply Lemma 2 (`P2`).
    have hγHat_le : guessVal ε iHat ≤ (1 + ε) * optFairRadiusReal d (window n t) col cap := by
      by_cases hlt_min : minExp dmin ε < iHat
      · set j : ℤ := iHat - 1
        have hj_mem : j ∈ exps :=
          (Finset.mem_sort _).mpr (mem_guessExponents_iff.mpr ⟨by omega, by omega⟩)
        have hj_not : ¬ guessPassesQuery d k ε gStOf j :=
          hmin_g j hj_mem (sort_pairwise_lt _) (by omega)
        have hlt_opt : guessVal ε j < optFairRadiusReal d (window n t) col cap := by
          have hinv_j := runGuess_invariant hself hsymm col cap hcap hn k le_rfl
            (guessVal_pos hε0 j).le t
          by_cases hav_j : (gStOf j).av.card ≤ k
          · have hC_gt : k < (queryGreedyCluster d k (guessVal ε j)
                ((gStOf j).rv.sort (· ≤ ·)) ∅).1.card := by
              by_contra hle; exact hj_not (guessPassesQuery_iff.mpr ⟨hav_j, Nat.le_of_not_lt hle⟩)
            let C := (queryGreedyCluster d k (guessVal ε j) ((gStOf j).rv.sort (· ≤ ·)) ∅).1
            let M := C.toList
            have hM_sub : ∀ v ∈ M, v ∈ window n t := fun v hv ↦ by
              have hvL :=
                (queryGreedyCluster_subset (Finset.mem_toList.mp hv)).resolve_left (by simp)
              exact hinv_j.rv_sub ((Finset.mem_sort _).mp hvL)
            have hM_pair : M.Pairwise fun a b ↦ 2 * guessVal ε j < d a b := by
              have hnd : M.Nodup := Finset.nodup_toList C
              rw [List.pairwise_iff_get]
              intro u₁ u₂ hlt
              have hne : M.get u₁ ≠ M.get u₂ := fun hEq ↦
                hlt.ne ((List.nodup_iff_injective_get.mp hnd) hEq)
              exact queryGreedyCluster_pairwise hsymm (by simp)
                (M.get u₁) (Finset.mem_toList.mp (List.get_mem M u₁))
                (M.get u₂) (Finset.mem_toList.mp (List.get_mem M u₂)) hne
            exact lt_optFairRadiusReal_of_pairwise_lt hsymm htri hWne hcap hM_sub hM_pair
              (by simpa [M] using hC_gt)
          · push Not at hav_j
            let M := (gStOf j).av.toList
            have hM_sub : ∀ v ∈ M, v ∈ window n t := fun v hv ↦
              hinv_j.av_sub (Finset.mem_toList.mp hv)
            have hM_pair : M.Pairwise fun a b ↦ 2 * guessVal ε j < d a b := by
              have hnd : M.Nodup := Finset.nodup_toList _
              rw [List.pairwise_iff_get]
              intro u₁ u₂ hlt
              have hne : M.get u₁ ≠ M.get u₂ := fun hEq ↦
                hlt.ne ((List.nodup_iff_injective_get.mp hnd) hEq)
              exact hinv_j.av_pairwise
                (M.get u₁) (Finset.mem_toList.mp (List.get_mem M u₁))
                (M.get u₂) (Finset.mem_toList.mp (List.get_mem M u₂)) hne
            exact lt_optFairRadiusReal_of_pairwise_lt hsymm htri hWne hcap hM_sub hM_pair
              (by simpa [M] using hav_j)
        have hstep : guessVal ε iHat = (1 + ε) * guessVal ε j := by
          have : iHat = j + 1 := by omega
          rw [this, guessVal_add_one hε0 j]
        rw [hstep]; nlinarith
      · have hiHat_eq : iHat = minExp dmin ε := by omega
        obtain ⟨p, hpW, c, hcW, hpc⟩ :=
          optFairRadiusReal_exists_dist (d := d) (col := col) hWne hcap
        have hdmin_le_opt : dmin ≤ optFairRadiusReal d (window n t) col cap := by
          rcases hDistMin p hpW c hcW with h0 | hge
          · linarith
          · linarith
        have hγ_le_dmin : guessVal ε iHat ≤ dmin := hiHat_eq ▸ guessVal_minExp_le hdmin hε0
        nlinarith
    have hγHat_pos : 0 < guessVal ε iHat := guessVal_pos hε0 iHat
    have hP1 := coreset_optFairRadiusReal_le htri (by positivity) hcoreset hWne hcap
    obtain ⟨hAlgFair, hAlgRad⟩ := halg.apply hrvFair_ne
    have hP2 := (coreset_property_P2 htri hcoreset hWne hAlgFair hAlgRad).2
    refine hP2.trans (WithTop.coe_le_coe.mpr ?_)
    have hstep1 : α * optFairRadiusReal d (stOf iHat).rvFair col cap + 4 * guessVal ε iHat ≤
        α * (optFairRadiusReal d (window n t) col cap + 2 * (4 * guessVal ε iHat)) +
          4 * guessVal ε iHat := by nlinarith
    have hmono : (1 + 2 * α) * (4 * guessVal ε iHat) ≤
        (1 + 2 * α) * (4 * ((1 + ε) * optFairRadiusReal d (window n t) col cap)) := by
      have : 0 ≤ 1 + 2 * α := by linarith
      nlinarith
    have hcalc : α * optFairRadiusReal d (window n t) col cap +
        (1 + 2 * α) * (4 * ((1 + ε) * optFairRadiusReal d (window n t) col cap)) =
        (9 * α + 4 + 4 * (1 + 2 * α) * ε) * optFairRadiusReal d (window n t) col cap := by ring
    linarith

/-- **Corollary 2 (`cor:gen`)**: instantiating the dimensionality-independent variant with the
sequential 3-approximation fair center algorithm `jonesFairCenter` (`α = 3`) yields, for any
`ε ∈ (0, 1)` and monotone `T_alg`, a `(31 + 28 ε)`-approximate fair center solution in
`O(k^2 log Δ / ε)` working memory and update time and `O(k^2 log Δ / ε + T_alg(4 k^2))` query
time, completely independent of the doubling dimension. -/
theorem corollary_dim_independent {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hnonneg : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {dmin dmax ε : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hDistMax : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v ≤ dmax)
    (hDistMin : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 ∨ dmin ≤ d u v)
    (hPosOrInj : 0 < optFairRadiusReal d (window n t) col cap ∨
      ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 → u = v)
    {T_alg : ℕ → ℕ} (hTmono : Monotone T_alg) :
    let k := ∑ i : ι, cap i
    let stOf : ℤ → DimIndepState := fun i ↦ runDimIndep d col cap n k (guessVal ε i) t
    let sol := queryDimIndepSolution d k dmin dmax ε stOf (jonesFairCenter d col cap)
    IsFairSolution (window n t) col cap sol ∧
      clusterRadius d (window n t) sol ≤
        (((31 + 28 * ε) * optFairRadiusReal d (window n t) col cap : ℝ) : WithTop ℝ) ∧
      (totalDimIndepMemory d col cap n k dmin dmax ε t : ℝ) ≤
        10 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) ∧
      (totalDimIndepUpdateCost d col cap n k dmin dmax ε t : ℝ) ≤
        46 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) ∧
      (queryDimIndepTotalCost d k dmin dmax ε stOf T_alg : ℝ) ≤
        9 * (k : ℝ) ^ 2 * (2 * Real.log (dmax / dmin) / ε + 3) + (T_alg (4 * k ^ 2) : ℝ) := by
  have hjones := jonesFairCenter_isApproxFairCenterAlg hself hnonneg hsymm htri col cap hcap
  have hmain := corollary_dim_independent_general hself hnonneg hsymm htri col cap hcap hn ht
    hdmin hdle hε0 hε1 (by norm_num : (0 : ℝ) ≤ 3) hDistMax hDistMin hPosOrInj hjones hTmono
  have hconst : (9 * (3 : ℝ) + 4 + 4 * (1 + 2 * 3) * ε) = 31 + 28 * ε := by ring
  simpa only [hconst] using hmain

/-! ### Unconditional joint non-vacuity witness on a concrete 2-color metric stream -/

private lemma hasDoublingDim_real_two (W : Finset ℝ) : HasDoublingDim W 2 := by
  classical
  rw [hasDoublingDim_iff]
  refine ⟨by norm_num, fun x _ R hR ↦ ?_⟩
  let P : Fin 4 → ℝ → Prop := fun b t ↦
    match b with
    | ⟨0, _⟩ => x - R ≤ t ∧ t ≤ x - R / 2
    | ⟨1, _⟩ => x - R / 2 ≤ t ∧ t ≤ x
    | ⟨2, _⟩ => x ≤ t ∧ t ≤ x + R / 2
    | ⟨3, _⟩ => x + R / 2 ≤ t ∧ t ≤ x + R
  let I : Fin 4 → Finset ℝ := fun b ↦ W.filter fun p ↦ P b p
  let C : Finset ℝ := Finset.univ.biUnion fun b : Fin 4 ↦
    if h : (I b).Nonempty then {Classical.choose h} else ∅
  refine ⟨C, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, _, hcb⟩ := Finset.mem_biUnion.mp hc
    by_cases hne : (I b).Nonempty
    · simp only [hne, ↓reduceDIte, Finset.mem_singleton] at hcb
      rw [hcb]; exact (Finset.mem_filter.mp (Classical.choose_spec hne)).1
    · simp only [hne, ↓reduceDIte, Finset.notMem_empty] at hcb
  · have hle : C.card ≤ ∑ b : Fin 4,
        (if h : (I b).Nonempty then ({Classical.choose h} : Finset ℝ).card else 0) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ ?_)
      split_ifs <;> simp
    have hsum4 : (∑ b : Fin 4,
        if h : (I b).Nonempty then ({Classical.choose h} : Finset ℝ).card else 0) ≤ 4 := by
      calc
        (∑ b : Fin 4,
            if h : (I b).Nonempty then ({Classical.choose h} : Finset ℝ).card else 0)
            ≤ ∑ _b : Fin 4, (1 : ℕ) :=
          Finset.sum_le_sum fun b _ ↦ by split_ifs <;> simp
        _ = 4 := by simp
    norm_num; exact hle.trans hsum4
  · intro p hp hxp
    rw [Real.dist_eq] at hxp
    have hbounds : x - R ≤ p ∧ p ≤ x + R := by have := abs_le.mp hxp; constructor <;> linarith
    have hmemI : ∀ b q, q ∈ I b ↔ q ∈ W ∧ P b q := fun _ _ ↦ Finset.mem_filter
    have hex_b : ∃ b : Fin 4, p ∈ I b := by
      by_cases h1 : p ≤ x - R / 2
      · exact ⟨⟨0, by decide⟩, (hmemI ⟨0, by decide⟩ p).mpr ⟨hp, by linarith, h1⟩⟩
      · by_cases h2 : p ≤ x
        · exact ⟨⟨1, by decide⟩, (hmemI ⟨1, by decide⟩ p).mpr ⟨hp, by linarith, h2⟩⟩
        · by_cases h3 : p ≤ x + R / 2
          · exact ⟨⟨2, by decide⟩, (hmemI ⟨2, by decide⟩ p).mpr ⟨hp, by linarith, h3⟩⟩
          · exact ⟨⟨3, by decide⟩, (hmemI ⟨3, by decide⟩ p).mpr ⟨hp, by linarith, by linarith⟩⟩
    obtain ⟨b, hpb⟩ := hex_b
    have hne : (I b).Nonempty := ⟨p, hpb⟩
    let c := Classical.choose hne
    have hcI : c ∈ I b := Classical.choose_spec hne
    refine ⟨c, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by simp [hne, c]⟩, ?_⟩
    rw [Real.dist_eq]
    have hpc : P b p := ((hmemI b p).mp hpb).2
    have hcc : P b c := ((hmemI b c).mp hcI).2
    fin_cases b
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith
    · simp only [P] at hpc hcc; rw [abs_le]; constructor <;> linarith

/-- **Joint non-vacuity witness** on the concrete non-degenerate 2-color real-line stream
`stream s = (s : ℝ)` (`col s = s % 2`, `cap = ![1, 1]`, `k = 2`, `n = 4`, `t = 5`, `dmin = 1`,
`dmax = 3`, `ε = 1 / 2`, `β = 1`, `D = 2`, `T_alg m = m ^ 2`), simultaneously inhabiting and
instantiating Corollary 1 (hence Theorem 1), repaired Theorems 2–3, and Corollary 2 with strictly
positive optimal fair radius `0 < OPT_{W_5}`. -/
theorem nonvacuity_main_theorems :
    let stream : ℕ → ℝ := fun s ↦ (s : ℝ)
    let d : ℕ → ℕ → ℝ := fun u v ↦ dist (stream u) (stream v)
    let col : ℕ → Fin 2 := fun s ↦ ⟨s % 2, Nat.mod_lt s (by decide)⟩
    let cap : Fin 2 → ℕ := fun _ ↦ 1
    let k := ∑ i : Fin 2, cap i
    let δ := (1 / 2 : ℝ) / ((1 + 1) * (1 + 2 * 3))
    let c := 32 * (1 + 1 : ℝ) * (1 + 2 * 3)
    let stOf : ℤ → GuessState := fun i ↦ runGuess d col cap 4 k δ (guessVal 1 i) 5
    let sol1 := querySolution d k 1 3 1 stOf (jonesFairCenter d col cap)
    let dStOf : ℤ → DimIndepState := fun i ↦ runDimIndep d col cap 4 k (guessVal (1 / 2) i) 5
    let sol2 := queryDimIndepSolution d k 1 3 (1 / 2) dStOf (jonesFairCenter d col cap)
    0 < optFairRadiusReal d (window 4 5) col cap ∧
      IsFairSolution (window 4 5) col cap sol1 ∧
      clusterRadius d (window 4 5) sol1 ≤
        ((((3 + 1 / 2 : ℝ) * optFairRadiusReal d (window 4 5) col cap) : ℝ) : WithTop ℝ) ∧
      (totalWorkingMemory d col cap 4 k 1 3 1 δ 5 : ℝ) ≤
        18 * (k : ℝ) ^ 2 * (Real.log (3 / 1) / Real.log (1 + 1) + 3) * (c / (1 / 2)) ^ (2 : ℝ) ∧
      (totalUpdateCost d col cap 4 k 1 3 1 δ 5 : ℝ) ≤
        114 * (k : ℝ) ^ 2 * (Real.log (3 / 1) / Real.log (1 + 1) + 3) * (c / (1 / 2)) ^ (2 : ℝ) ∧
      (queryTotalCost d k 1 3 1 stOf (fun m ↦ m ^ 2) : ℝ) ≤
        9 * (k : ℝ) ^ 2 * (Real.log (3 / 1) / Real.log (1 + 1) + 3) +
          ((⌊8 * (k : ℝ) ^ 2 * (c / (1 / 2)) ^ (2 : ℝ)⌋₊ ^ 2 : ℕ) : ℝ) ∧
      IsFairSolution (window 4 5) col cap sol2 ∧
      clusterRadius d (window 4 5) sol2 ≤
        ((((31 + 28 * (1 / 2 : ℝ)) * optFairRadiusReal d (window 4 5) col cap) : ℝ) : WithTop ℝ)
          := by
  intro stream d col cap k δ c stOf sol1 dStOf sol2
  have hself : ∀ x, d x x = 0 := fun x ↦ dist_self _
  have hnonneg : ∀ x y, 0 ≤ d x y := fun _ _ ↦ dist_nonneg
  have hsymm : ∀ x y, d x y = d y x := fun _ _ ↦ dist_comm _ _
  have htri : ∀ x y z, d x z ≤ d x y + d y z := fun _ _ _ ↦ dist_triangle _ _ _
  have hcap : ∀ i : Fin 2, 0 < cap i := fun _ ↦ by decide
  have hDistMax : ∀ u ∈ window 4 5, ∀ v ∈ window 4 5, d u v ≤ 3 := by
    intro u hu v hv
    rw [mem_window_iff] at hu hv
    simp only [d, stream, Real.dist_eq]
    rw [abs_le]
    have hu1 : (2 : ℝ) ≤ u := by exact_mod_cast (by omega : 2 ≤ u)
    have hu2 : (u : ℝ) ≤ 5 := by exact_mod_cast hu.2
    have hv1 : (2 : ℝ) ≤ v := by exact_mod_cast (by omega : 2 ≤ v)
    have hv2 : (v : ℝ) ≤ 5 := by exact_mod_cast hv.2
    constructor <;> linarith
  have hDistMin : ∀ u ∈ window 4 5, ∀ v ∈ window 4 5, d u v = 0 ∨ 1 ≤ d u v := by
    intro u _ v _
    by_cases huv : u = v
    · subst huv; exact Or.inl (hself u)
    · right
      simp only [d, stream, Real.dist_eq]
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (v : ℝ) + 1 ≤ u := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
  have hInj : ∀ u ∈ window 4 5, ∀ v ∈ window 4 5, d u v = 0 → u = v := by
    intro u _ v _ h0
    simp only [d, stream, dist_eq_zero] at h0
    exact Nat.cast_injective h0
  have hOpt_pos : 0 < optFairRadiusReal d (window 4 5) col cap := by
    have hWne : (window 4 5).Nonempty := window_nonempty (by omega) (by omega)
    let M : List ℕ := [2, 3, 4]
    have hMsub : ∀ v ∈ M, v ∈ window 4 5 := by
      intro v hv; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> rw [mem_window_iff] <;> omega
    have hMpair : M.Pairwise fun a b ↦ 2 * (1 / 4 : ℝ) < d a b := by
      simp only [M, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, d, stream, Real.dist_eq]
      norm_num
    have hMlen : ∑ i : Fin 2, cap i < M.length := by decide
    have hlt := lt_optFairRadiusReal_of_pairwise_lt (col := col) hsymm htri hWne hcap hMsub hMpair
      hMlen
    linarith
  have hD : ∀ t' ∈ window 4 5, doublingDim (windowPoints stream 4 t') ≤ 2 := fun t' _ ↦
    doublingDim_le (hasDoublingDim_real_two _)
  have hDprev : ∀ t' ∈ window 4 (5 - 1), doublingDim (windowPoints stream 4 t') ≤ 2 := fun t' _ ↦
    doublingDim_le (hasDoublingDim_real_two _)
  have hTmono : Monotone (fun m : ℕ ↦ m ^ 2) := fun _ _ h ↦ Nat.pow_le_pow_left h 2
  have hCor1 := corollary_approx_three_plus_eps hself hnonneg hsymm htri col cap hcap
    (by omega) (by omega) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hDistMax hDistMin
  have hThm2 := theorem_space stream col cap hcap (by omega)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2) hD
  have hThm3u := theorem_time_update stream col cap hcap (by omega) (by omega)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 2) hDprev
  have hThm3q := theorem_time_query stream col cap hcap (by omega)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 3) hD hTmono
  have hCor2 := corollary_dim_independent hself hnonneg hsymm htri col cap hcap
    (by omega) (by omega) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hDistMax hDistMin (Or.inr hInj) hTmono
  exact ⟨hOpt_pos, hCor1.1, hCor1.2, hThm2, hThm3u, hThm3q, hCor2.1, hCor2.2.1⟩

end Papers.arxiv_2503_05260
