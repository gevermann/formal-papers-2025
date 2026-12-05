module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Basu, "Competing Bandits in Matching
   Markets via Super Stability", arXiv:2506.15926 (v2), https://arxiv.org/abs/2506.15926.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15926.LowerBound
public import Papers.arxiv_2506_15926.WideSubLogPolicy

import Mathlib.Tactic

/-!
# Cover-Based Regret Lower Bound and Boundary Ranks (`arxiv-2506.15926v2`, §5 and Apps. D–E)

This module formalizes Section 5 (*General Instances*, `lower.tex:67–85`) and Appendices D–E
(`appendix_lower_v2.tex:56–126`, `proof_app_lower.tex:37–95`) of Soumya Basu,
*"Competing Bandits in Matching Markets via Super Stability"* (`arXiv:2506.15926v2`) under
standard Lean axioms:

1. **Boundary admissible ranks and `θ`-locked partial rankings**: `IsThetaLocked`,
   `boundaryAdmissibleRanks` (`B(θ)`), `exists_boundaryAdmissible_le`,
   `nonempty_boundaryAdmissibleRanks`, and `exists_locked_of_mem_boundaryAdmissible`.
2. **Decomposition of `Λ_A(θ)` and vanishing lower bound**: `OpenTriplet`, `IsOpenTripletFor`,
   `ReversesTriplet`, `openTriplet_locked_endpoint_of_mem_boundaryAdmissible`, `lemm_lambda_decomp`
   (Lemma 12.2, `\label{lemm:lambda_decomp}`), and `corr_wide_sub_log` (Corollary 4,
   `\label{corr:wide_sub_log}`, including the uniformly good `O_θ(1)`-regret policy).
3. **Minimal covers, variational `kl(θ, C)`, and exclusive cover groups**: `coverSupport`,
   `coverRealizeSet` (`Λ_C`), `IsMinimalCover` (`Cover(θ)`), `worstNonStableKL`, `coverKL`
   (`kl(θ, C)`, Eq. (12)), `coverKL_pos_of_isMinimalCover`, `lemm_opt_lambda_c` (Lemma 13.3),
   `IsMatchingDisjointCoverGroup` (`CG(θ)`, Definition 12) and its pairwise equivalence
   `isMatchingDisjointCoverGroup_iff_pairwise`, `lemm_dual_lower` (Lemma 13.2), and
   `thm_centralized_lower_final` (Theorem 12.3, `\label{thm:centralized_lower_final}`), plus
   non-vacuity witnesses `exists_two_cover_exclusive_group_fin1_3` and `exists_wide_sub_log_fin2_2`.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter GameTheory InformationTheory Optimization.CrossEntropy Relation

namespace Papers.arxiv_2506_15926

open scoped Papers.arxiv_2506_15926

private theorem finite_pequiv (α β : Type*) [Finite α] [Finite β] : Finite (α ≃. β) :=
  Finite.of_injective (fun M : α ≃. β ↦ (M : α → Option β)) fun _ _ h ↦ PEquiv.ext (congrFun h)

@[instance_reducible]
private noncomputable def fintypePEquiv (N K : ℕ) : Fintype (Fin N ≃. Fin K) :=
  let _ := finite_pequiv (Fin N) (Fin K); Fintype.ofFinite _

private noncomputable def p15 : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
private noncomputable def p45 : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
private noncomputable def p12 : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def p910 : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩

private lemma two_mul_sq_sub_le_binaryKLDiv (p q : unitInterval) (hf : binaryKL p q ≠ ⊤) :
    2 * ((p : ℝ) - (q : ℝ)) ^ 2 ≤ binaryKLDiv (p : ℝ) (q : ℝ) := by
  have h1 := ofReal_two_mul_sq_sub_le_binaryKL p q
  have h2 : binaryKL p q = ENNReal.ofReal (binaryKLDiv (p : ℝ) (q : ℝ)) := by
    rw [← toReal_binaryKL_eq_binaryKLDiv hf, ENNReal.ofReal_toReal hf]
  rwa [h2, ENNReal.ofReal_le_ofReal_iff (toReal_binaryKL_eq_binaryKLDiv hf ▸
    ENNReal.toReal_nonneg)] at h1

section BoundaryAdmissible

/-- A partial ranking `(Pu, Pa)` is `θ`-locked (Definition 10, `appendix_lower_v2.tex:59–60`) iff
every pair of arms locked with user `i` and every pair of users locked with arm `j` agree strictly
with `θ`. -/
def IsThetaLocked {N K : ℕ} (θ : BanditParams N K)
    (Pu : Fin N → Digraph (Fin K)) (Pa : Fin K → Digraph (Fin N)) : Prop :=
  (∀ (i : Fin N) (j j' : Fin K), (i, j) ∈ lockedPairs θ → (i, j') ∈ lockedPairs θ →
    (userStrictPref Pu i j j' ↔ @LT.lt (Fin K) (θ.userRank i).toLT j' j)) ∧
  (∀ (j : Fin K) (i i' : Fin N), (i, j) ∈ lockedPairs θ → (i', j) ∈ lockedPairs θ →
    (armStrictPref Pa j i i' ↔ @LT.lt (Fin N) (θ.armRank j).toLT i' i))

theorem isThetaLocked_def {N K : ℕ} (θ : BanditParams N K)
    (Pu : Fin N → Digraph (Fin K)) (Pa : Fin K → Digraph (Fin N)) : IsThetaLocked θ Pu Pa =
      ((∀ (i : Fin N) (j j' : Fin K), (i, j) ∈ lockedPairs θ → (i, j') ∈ lockedPairs θ →
        (userStrictPref Pu i j j' ↔ @LT.lt (Fin K) (θ.userRank i).toLT j' j)) ∧
      (∀ (j : Fin K) (i i' : Fin N), (i, j) ∈ lockedPairs θ → (i', j) ∈ lockedPairs θ →
        (armStrictPref Pa j i i' ↔ @LT.lt (Fin N) (θ.armRank j).toLT i' i))) := by rfl

theorem isThetaLocked_iff {N K : ℕ} {θ : BanditParams N K}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)} : IsThetaLocked θ Pu Pa ↔
      (∀ (i : Fin N) (j j' : Fin K), (i, j) ∈ lockedPairs θ → (i, j') ∈ lockedPairs θ →
        (userStrictPref Pu i j j' ↔ @LT.lt (Fin K) (θ.userRank i).toLT j' j)) ∧
      (∀ (j : Fin K) (i i' : Fin N), (i, j) ∈ lockedPairs θ → (i', j) ∈ lockedPairs θ →
        (armStrictPref Pa j i i' ↔ @LT.lt (Fin N) (θ.armRank j).toLT i' i)) := by rfl

theorem isThetaLocked_of_lockedPairs_eq {N K : ℕ} {θ lam : BanditParams N K}
    (hlock : ∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1) :
    IsThetaLocked θ (strictToDigraph lam.userRank) (strictToDigraph lam.armRank) := by
  rw [isThetaLocked_iff]; refine ⟨fun i j j' hj hj' ↦ ?_, fun j i i' hi hi' ↦ ?_⟩
  · rw [userStrictPref_strictToDigraph, lam.userRank_lt_iff, θ.userRank_lt_iff,
      (hlock (i, j) hj).1, (hlock (i, j') hj').1]
  · rw [armStrictPref_strictToDigraph, lam.armRank_lt_iff, θ.armRank_lt_iff,
      (hlock (i, j) hi).2, (hlock (i', j) hi').2]

private lemma strictToDigraph_compat {N K : ℕ} (θ : BanditParams N K) :
    (θ.userRank, θ.armRank) ∈
      compatibleFullRanks (strictToDigraph θ.userRank) (strictToDigraph θ.armRank) :=
  (mem_compatibleFullRanks_iff).mpr ((isCompatibleFullRank_iff
    (isPartialRank_strictToDigraph θ.userRank θ.armRank)).mpr
      ⟨fun _ _ _ h ↦ (userStrictPref_strictToDigraph _ _ _ _).mp h,
       fun _ _ _ h ↦ (armStrictPref_strictToDigraph _ _ _ _).mp h⟩)

/-- Boundary admissible set `B(θ)` (`appendix_lower_v2.tex:62`) of admissible partial rankings
minimal under strict-preference (transitive-closure) inclusion. -/
def boundaryAdmissibleRanks {N K : ℕ} (θ : BanditParams N K) :
    Set ((Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) :=
  {P ∈ admissiblePartialRanks θ.userRank θ.armRank |
    ∀ P' ∈ admissiblePartialRanks θ.userRank θ.armRank,
      (∀ i j j', userStrictPref P'.1 i j j' → userStrictPref P.1 i j j') →
      (∀ j i i', armStrictPref P'.2 j i i' → armStrictPref P.2 j i i') →
      (∀ i j j', userStrictPref P.1 i j j' → userStrictPref P'.1 i j j') ∧
      (∀ j i i', armStrictPref P.2 j i i' → armStrictPref P'.2 j i i')}

theorem boundaryAdmissibleRanks_def {N K : ℕ} (θ : BanditParams N K) :
    boundaryAdmissibleRanks θ = {P ∈ admissiblePartialRanks θ.userRank θ.armRank |
      ∀ P' ∈ admissiblePartialRanks θ.userRank θ.armRank,
        (∀ i j j', userStrictPref P'.1 i j j' → userStrictPref P.1 i j j') →
        (∀ j i i', armStrictPref P'.2 j i i' → armStrictPref P.2 j i i') →
        (∀ i j j', userStrictPref P.1 i j j' → userStrictPref P'.1 i j j') ∧
        (∀ j i i', armStrictPref P.2 j i i' → armStrictPref P'.2 j i i')} := by rfl

theorem mem_boundaryAdmissibleRanks_iff {N K : ℕ} {θ : BanditParams N K}
    {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))} :
    P ∈ boundaryAdmissibleRanks θ ↔ P ∈ admissiblePartialRanks θ.userRank θ.armRank ∧
      ∀ P' ∈ admissiblePartialRanks θ.userRank θ.armRank,
        (∀ i j j', userStrictPref P'.1 i j j' → userStrictPref P.1 i j j') →
        (∀ j i i', armStrictPref P'.2 j i i' → armStrictPref P.2 j i i') →
        (∀ i j j', userStrictPref P.1 i j j' → userStrictPref P'.1 i j j') ∧
        (∀ j i i', armStrictPref P.2 j i i' → armStrictPref P'.2 j i i') := by rfl

private lemma compatibleFullRanks_subset_of_strictPref_le {U A : Type*}
    {P₀ P : (U → Digraph A) × (A → Digraph U)}
    (hu : ∀ i j j', userStrictPref P₀.1 i j j' → userStrictPref P.1 i j j')
    (ha : ∀ j i i', armStrictPref P₀.2 j i i' → armStrictPref P.2 j i i') :
    compatibleFullRanks P.1 P.2 ⊆ compatibleFullRanks P₀.1 P₀.2 := fun _ hF ↦ by
  rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_def, isCompatible_iff] at hF ⊢
  exact ⟨fun i j j' hf hp ↦ hF.1 i j j' hf (hu i j' j hp),
    fun j i i' hf hp ↦ hF.2 j i i' hf (ha j i' i hp)⟩

private noncomputable def prefCard {N K : ℕ}
    (P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))) : ℕ := by classical
  exact (Finset.univ.filter fun p : Fin N × Fin K × Fin K ↦ userStrictPref P.1 p.1 p.2.1 p.2.2).card
    + (Finset.univ.filter fun q : Fin K × Fin N × Fin N ↦ armStrictPref P.2 q.1 q.2.1 q.2.2).card

private lemma exists_boundaryAdmissible_le_aux {N K : ℕ} (θ : BanditParams N K) :
    ∀ n (P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))),
      prefCard P = n → P ∈ admissiblePartialRanks θ.userRank θ.armRank →
      ∃ P₀ ∈ boundaryAdmissibleRanks θ,
        (∀ i j j', userStrictPref P₀.1 i j j' → userStrictPref P.1 i j j') ∧
        (∀ j i i', armStrictPref P₀.2 j i i' → armStrictPref P.2 j i i') := by classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hn hP'; by_cases hmin : P ∈ boundaryAdmissibleRanks θ
    · exact ⟨P, hmin, fun _ _ _ h ↦ h, fun _ _ _ h ↦ h⟩
    · rw [mem_boundaryAdmissibleRanks_iff] at hmin; push Not at hmin
      obtain ⟨Q, hQ, huQ, haQ, hnot⟩ := hmin hP'
      have hsub_u : (Finset.univ.filter fun p : Fin N × Fin K × Fin K ↦
          userStrictPref Q.1 p.1 p.2.1 p.2.2) ⊆
          (Finset.univ.filter fun p ↦ userStrictPref P.1 p.1 p.2.1 p.2.2) := fun _ hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huQ _ _ _ (Finset.mem_filter.mp hp).2⟩
      have hsub_a : (Finset.univ.filter fun q : Fin K × Fin N × Fin N ↦
          armStrictPref Q.2 q.1 q.2.1 q.2.2) ⊆
          (Finset.univ.filter fun q ↦ armStrictPref P.2 q.1 q.2.1 q.2.2) := fun _ hq ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, haQ _ _ _ (Finset.mem_filter.mp hq).2⟩
      have hcard_lt : prefCard Q < prefCard P := by
        change _ + _ < _ + _
        have hle_u := Finset.card_le_card hsub_u; have hle_a := Finset.card_le_card hsub_a
        by_cases huser : ∀ i j j', userStrictPref P.1 i j j' → userStrictPref Q.1 i j j'
        · obtain ⟨j, i, i', hp, hnq⟩ := hnot huser
          have := Finset.card_lt_card ⟨hsub_a, fun h ↦ hnq (Finset.mem_filter.mp
            (h (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i, i'), hp⟩))).2⟩; omega
        · obtain ⟨i, j, j', hp, hnq⟩ : ∃ i j j', userStrictPref P.1 i j j' ∧
            ¬ userStrictPref Q.1 i j j' := by by_contra h; push Not at h; exact huser h
          have := Finset.card_lt_card ⟨hsub_u, fun h ↦ hnq (Finset.mem_filter.mp
            (h (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, j'), hp⟩))).2⟩; omega
      obtain ⟨P₀, hP₀, hu₀, ha₀⟩ := ih (prefCard Q) (hn ▸ hcard_lt) Q rfl hQ
      exact ⟨P₀, hP₀, fun i j j' h ↦ huQ i j j' (hu₀ i j j' h),
        fun j i i' h ↦ haQ j i i' (ha₀ j i i' h)⟩

/-- Every admissible partial ranking refines a minimal boundary admissible partial ranking. -/
theorem exists_boundaryAdmissible_le {N K : ℕ} (θ : BanditParams N K)
    {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP : P ∈ admissiblePartialRanks θ.userRank θ.armRank) : ∃ P₀ ∈ boundaryAdmissibleRanks θ,
      (∀ i j j', userStrictPref P₀.1 i j j' → userStrictPref P.1 i j j') ∧
      (∀ j i i', armStrictPref P₀.2 j i i' → armStrictPref P.2 j i i') ∧
      compatibleFullRanks P.1 P.2 ⊆ compatibleFullRanks P₀.1 P₀.2 :=
  let ⟨P₀, hP₀, hu, ha⟩ := exists_boundaryAdmissible_le_aux θ (prefCard P) P rfl hP
  ⟨P₀, hP₀, hu, ha, compatibleFullRanks_subset_of_strictPref_le hu ha⟩

theorem nonempty_boundaryAdmissibleRanks {N K : ℕ} (θ : BanditParams N K) :
    (boundaryAdmissibleRanks θ).Nonempty := ⟨_, (exists_boundaryAdmissible_le θ
      (strictToDigraph_mem_admissible θ.userRank θ.armRank)).choose_spec.1⟩

private lemma update_digraph_sub {m n : ℕ} {D : Fin m → Digraph (Fin n)} {i₀ : Fin m}
    {Di : Digraph (Fin n)} (hDi : ∀ x y, Di.Adj x y → TransGen (D i₀).Adj x y) (u : Fin m)
    (x y : Fin n) (h : TransGen (Function.update D i₀ Di u).Adj x y) : TransGen (D u).Adj x y := by
  by_cases hu : u = i₀
  · subst hu; simp only [Function.update_self] at h
    exact h.rec (fun e ↦ hDi _ _ e) fun _ e ih ↦ .trans ih (hDi _ _ e)
  · simpa [Function.update_of_ne hu] using h

private lemma exists_locked_half_aux {m n : ℕ}
    {ru : Fin m → LinearOrder (Fin n)} {ra : Fin n → LinearOrder (Fin m)}
    {P : (Fin m → Digraph (Fin n)) × (Fin n → Digraph (Fin m))}
    (hPadm_mem : P ∈ admissiblePartialRanks ru ra) (hmin : ∀ P' ∈ admissiblePartialRanks ru ra,
      (∀ i j j', userStrictPref P'.1 i j j' → userStrictPref P.1 i j j') →
      (∀ j i i', armStrictPref P'.2 j i i' → armStrictPref P.2 j i i') →
      (∀ i j j', userStrictPref P.1 i j j' → userStrictPref P'.1 i j j') ∧
      (∀ j i i', armStrictPref P.2 j i i' → armStrictPref P'.2 j i i'))
    {M : Fin m ≃. Fin n} (hM : M ∈ superStableMatchings P.1 P.2)
    (i : Fin m) (j j' : Fin n) (hij : userStrictPref P.1 i j j') : M i = some j := by
  have hPadm := (isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hPadm_mem)
  have hno := isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM); by_contra hne
  let Di : Digraph (Fin n) := ⟨fun x y ↦ userStrictPref P.1 i x y ∧ x ≠ j⟩
  let Pu' := Function.update P.1 i Di
  have hle : ∀ u x y, userStrictPref Pu' u x y → userStrictPref P.1 u x y := fun u x y h ↦
    (userStrictPref_def _ _ _ _).mpr (update_digraph_sub (Di := Di)
      (fun _ _ e ↦ (userStrictPref_def _ _ _ _).mp e.1) u x y ((userStrictPref_def _ _ _ _).mp h))
  have hss' : M ∈ superStableMatchings Pu' P.2 := by
    rw [mem_superStableMatchings_iff, isSuperStableMatching_iff]; intro u a hwb
    rw [isWeakBlockingPair_iff, userWeaklyPrefers_iff, armWeaklyPrefers_iff] at hwb
    by_cases hui : u = i
    · subst hui; by_cases ha_w : armWeaklyPrefers P.2 M a u
      · have hu_nw : ¬ userWeaklyPrefers P.1 M u a :=
          fun hu ↦ hno u a (isWeakBlockingPair_iff.mpr ⟨hu, ha_w⟩)
        rw [userWeaklyPrefers_iff] at hu_nw; push Not at hu_nw
        obtain ⟨a₀, ha₀, hp⟩ := hu_nw hwb.1.1
        exact hwb.1.2 a₀ ha₀ ((userStrictPref_def _ _ _ _).mpr (by
          dsimp [Pu', Di]; rw [Function.update_self]; exact .single ⟨hp, fun h ↦ hne (h ▸ ha₀)⟩))
      · exact ha_w (armWeaklyPrefers_iff.mpr hwb.2)
    · refine hno u a (isWeakBlockingPair_iff.mpr ⟨userWeaklyPrefers_iff.mpr ⟨hwb.1.1,
        fun a₀ ha₀ hp ↦ hwb.1.2 a₀ ha₀ ?_⟩, armWeaklyPrefers_iff.mpr hwb.2⟩)
      rw [userStrictPref_def] at hp ⊢; dsimp [Pu']; rwa [Function.update_of_ne hui]
  have hmin' := (hmin (Pu', P.2) ((mem_admissiblePartialRanks_iff).mpr
    ((isAdmissiblePartialRank_iff).mpr ⟨(isPartialRank_iff).mpr ⟨fun u x hx ↦
        (isPartialRank_iff.mp hPadm.1).1 u x ((userStrictPref_def _ _ _ _).mp (hle u x x
          ((userStrictPref_def _ _ _ _).mpr hx))), (isPartialRank_iff.mp hPadm.1).2⟩,
      compatibleFullRanks_subset_of_strictPref_le (P₀ := (Pu', P.2)) (P := P)
        hle (fun _ _ _ h ↦ h) hPadm.2.1, ⟨M, hss'⟩⟩)) hle (fun _ _ _ h ↦ h)).1 i j j' hij
  rw [userStrictPref_def] at hmin'; dsimp [Pu', Di] at hmin'; rw [Function.update_self] at hmin'
  exact (TransGen.head'_iff.mp hmin').choose_spec.1.2 rfl

private lemma flip_superStable {m n : ℕ} {Pu : Fin m → Digraph (Fin n)}
    {Pa : Fin n → Digraph (Fin m)} {M : Fin m ≃. Fin n} :
    M ∈ superStableMatchings Pu Pa ↔ M.symm ∈ superStableMatchings Pa Pu := by
  simp only [mem_superStableMatchings_iff, isSuperStableMatching_iff, isWeakBlockingPair_iff,
    userWeaklyPrefers_iff, armWeaklyPrefers_iff, userStrictPref_def, armStrictPref_def,
    PEquiv.symm_symm]
  exact ⟨fun h j i hc ↦ h i j ⟨hc.2, hc.1⟩, fun h i j hc ↦ h j i ⟨hc.2, hc.1⟩⟩

private lemma flip_adm {m n : ℕ} {ru : Fin m → LinearOrder (Fin n)}
    {ra : Fin n → LinearOrder (Fin m)} {Q : (Fin m → Digraph (Fin n)) × (Fin n → Digraph (Fin m))} :
    Q ∈ admissiblePartialRanks ru ra ↔ (Q.2, Q.1) ∈ admissiblePartialRanks ra ru := by
  simp only [mem_admissiblePartialRanks_iff, isAdmissiblePartialRank_iff, isPartialRank_iff,
    mem_compatibleFullRanks_iff, isCompatibleFullRank_def, isCompatible_iff,
    userStrictPref_def, armStrictPref_def]
  exact ⟨fun ⟨⟨hu, ha⟩, ⟨hcu, hca⟩, M, hM⟩ ↦ ⟨⟨ha, hu⟩, ⟨hca, hcu⟩, M.symm, flip_superStable.mp hM⟩,
    fun ⟨⟨ha, hu⟩, ⟨hca, hcu⟩, M, hM⟩ ↦
      ⟨⟨hu, ha⟩, ⟨hcu, hca⟩, M.symm, flip_superStable.mpr (by simpa using hM)⟩⟩

/-- Key structural property of minimal boundary rankings: every strict preference in `P ∈ B(θ)`
starts from the partner matched by every super-stable matching `M` of `P`. -/
theorem exists_locked_of_mem_boundaryAdmissible {N K : ℕ} {θ : BanditParams N K}
    {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP : P ∈ boundaryAdmissibleRanks θ) {M : Fin N ≃. Fin K}
    (hM : M ∈ superStableMatchings P.1 P.2) :
    (∀ i j j', userStrictPref P.1 i j j' → M i = some j ∧ (i, j) ∈ lockedPairs θ) ∧
    (∀ j i i', armStrictPref P.2 j i i' → M.symm j = some i ∧ (i, j) ∈ lockedPairs θ) := by
  have hM_th : M ∈ θ.stableMatchings :=
    θ.stableMatchings_eq ▸ superStableMatchings_subset_stableMatchings_of_mem_admissible hP.1 hM
  refine ⟨fun i j j' hij ↦ let h := exists_locked_half_aux hP.1 hP.2 hM i j j' hij
      ⟨h, (mem_lockedPairs_iff).mpr ⟨M, hM_th, h⟩⟩, fun j i i' hji ↦ ?_⟩
  have h := exists_locked_half_aux (flip_adm.mp hP.1) (fun Q hQ ha hu ↦ by
    simp only [userStrictPref_def, armStrictPref_def] at ha hu ⊢
    have h2 := hP.2 (Q.2, Q.1) (flip_adm.mpr hQ)
      (by simpa only [userStrictPref_def] using hu) (by simpa only [armStrictPref_def] using ha)
    simp only [userStrictPref_def, armStrictPref_def] at h2; exact ⟨h2.2, h2.1⟩)
    (flip_superStable.mp hM) j i i'
    ((userStrictPref_def _ _ _ _).mpr ((armStrictPref_def _ _ _ _).mp hji))
  exact ⟨h, (mem_lockedPairs_iff).mpr ⟨M, hM_th, M.eq_some_iff.mp h⟩⟩

end BoundaryAdmissible

section LemmaD2

/-- Triplet representing a strict pairwise preference `(i, j > j')` for user `i` or `(j, i > i')`
for arm `j` (`appendix_lower_v2.tex:68–70`). -/
inductive OpenTriplet (N K : ℕ) : Type
  | user (i : Fin N) (j j' : Fin K) : OpenTriplet N K
  | arm (j : Fin K) (i i' : Fin N) : OpenTriplet N K
  deriving DecidableEq, Repr

/-- `o` is a `θ`-open triplet for partial ranking `(Pu, Pa)` (`appendix_lower_v2.tex:68–70`). -/
def IsOpenTripletFor {N K : ℕ} (θ : BanditParams N K)
    (Pu : Fin N → Digraph (Fin K)) (Pa : Fin K → Digraph (Fin N)) (o : OpenTriplet N K) : Prop :=
  match o with
  | .user i j j' => userStrictPref Pu i j j' ∧ ((i, j) ∉ lockedPairs θ ∨ (i, j') ∉ lockedPairs θ)
  | .arm j i i' => armStrictPref Pa j i i' ∧ ((i, j) ∉ lockedPairs θ ∨ (i', j) ∉ lockedPairs θ)

theorem isOpenTripletFor_user_iff {N K : ℕ} {θ : BanditParams N K}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)} {i : Fin N} {j j' : Fin K} :
    IsOpenTripletFor θ Pu Pa (.user i j j') ↔
      userStrictPref Pu i j j' ∧ ((i, j) ∉ lockedPairs θ ∨ (i, j') ∉ lockedPairs θ) := by rfl

theorem isOpenTripletFor_arm_iff {N K : ℕ} {θ : BanditParams N K}
    {Pu : Fin N → Digraph (Fin K)} {Pa : Fin K → Digraph (Fin N)} {j : Fin K} {i i' : Fin N} :
    IsOpenTripletFor θ Pu Pa (.arm j i i') ↔
      armStrictPref Pa j i i' ∧ ((i, j) ∉ lockedPairs θ ∨ (i', j) ∉ lockedPairs θ) := by rfl

/-- Instance `lam` reverses triplet `o` (`j' >_{F_u(lam), i} j` or `i' >_{F_a(lam), j} i`). -/
def ReversesTriplet {N K : ℕ} (lam : BanditParams N K) (o : OpenTriplet N K) : Prop :=
  match o with
  | .user i j j' => @LT.lt (Fin K) (lam.userRank i).toLT j j'
  | .arm j i i' => @LT.lt (Fin N) (lam.armRank j).toLT i i'

@[simp]
theorem reversesTriplet_user_iff {N K : ℕ} {lam : BanditParams N K} {i : Fin N} {j j' : Fin K} :
    ReversesTriplet lam (.user i j j') ↔ (lam.μ i j : ℝ) < (lam.μ i j' : ℝ) := lam.userRank_lt_iff

@[simp]
theorem reversesTriplet_arm_iff {N K : ℕ} {lam : BanditParams N K} {j : Fin K} {i i' : Fin N} :
    ReversesTriplet lam (.arm j i i') ↔ (lam.γ j i : ℝ) < (lam.γ j i' : ℝ) := lam.armRank_lt_iff

/-- Structural lemma on `B(θ)`: every `θ`-open triplet `(i, j, j')` in `P ∈ B(θ)` has
`(i, j) ∈ lockedPairs θ` and `(i, j') ∉ lockedPairs θ` (and symmetrically for arm triplets). -/
theorem openTriplet_locked_endpoint_of_mem_boundaryAdmissible {N K : ℕ} {θ : BanditParams N K}
    {P : (Fin N → Digraph (Fin K)) × (Fin K → Digraph (Fin N))}
    (hP : P ∈ boundaryAdmissibleRanks θ) {o : OpenTriplet N K}
    (ho : IsOpenTripletFor θ P.1 P.2 o) : match o with
    | .user i j j' => (i, j) ∈ lockedPairs θ ∧ (i, j') ∉ lockedPairs θ
    | .arm j i i' => (i, j) ∈ lockedPairs θ ∧ (i', j) ∉ lockedPairs θ := by
  obtain ⟨M, hM⟩ :=
    ((isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP.1)).2.2
  have hlock := exists_locked_of_mem_boundaryAdmissible hP hM
  cases o with
  | user i j j' =>
    rw [isOpenTripletFor_user_iff] at ho
    have hij := (hlock.1 i j j' ho.1).2; exact ⟨hij, ho.2.resolve_left (not_not.mpr hij)⟩
  | arm j i i' =>
    rw [isOpenTripletFor_arm_iff] at ho
    have hij := (hlock.2 j i i' ho.1).2; exact ⟨hij, ho.2.resolve_left (not_not.mpr hij)⟩

/-- **Lemma 12.2 (`\label{lemm:lambda_decomp}`, `appendix_lower_v2.tex:64–72`)**:
`lam ∈ badParamsEq5 θ` iff `lam` agrees cardinally with `θ` on all locked pairs and reverses a
`θ`-open triplet for every `P ∈ boundaryAdmissibleRanks θ`. -/
theorem lemm_lambda_decomp {N K : ℕ} (θ lam : BanditParams N K) :
    lam ∈ badParamsEq5 θ ↔
      (∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1) ∧
      ∀ P ∈ boundaryAdmissibleRanks θ,
        ∃ o, IsOpenTripletFor θ P.1 P.2 o ∧ ReversesTriplet lam o := by
  rw [mem_badParamsEq5_iff]
  refine ⟨fun ⟨hnot_adm, hlock⟩ ↦ ⟨hlock, fun P hP ↦ ?_⟩, fun ⟨hlock, hrev⟩ ↦ ⟨?_, hlock⟩⟩
  · have hP_adm := (isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP.1)
    have hnot_compat : (lam.userRank, lam.armRank) ∉ compatibleFullRanks P.1 P.2 :=
      fun hc ↦ hnot_adm (Set.mem_iUnion₂.mpr ⟨P, hP.1, hc⟩)
    rw [mem_compatibleFullRanks_iff, isCompatibleFullRank_iff hP_adm.1] at hnot_compat
    obtain ⟨M, hM⟩ := hP_adm.2.2
    have hθc := (isCompatibleFullRank_iff hP_adm.1).mp ((mem_compatibleFullRanks_iff).mp hP_adm.2.1)
    by_cases huser : ∀ i j j', userStrictPref P.1 i j j' → @LT.lt (Fin K) (lam.userRank i).toLT j' j
    · obtain ⟨j, i, i', hji, hnot_lt⟩ : ∃ j i i',
          armStrictPref P.2 j i i' ∧ ¬ @LT.lt (Fin N) (lam.armRank j).toLT i' i := by
        by_contra h; push Not at h; exact hnot_compat ⟨huser, h⟩
      have hlt : @LT.lt (Fin N) (lam.armRank j).toLT i i' := @lt_of_le_of_ne _
        (lam.armRank j).toPartialOrder i i' ((@not_lt _ (lam.armRank j) i' i).mp hnot_lt)
        ((isPartialRank_iff.mp hP_adm.1).2 j |>.ne_of_transGen ((armStrictPref_def _ _ _ _).mp hji))
      refine ⟨.arm j i i', (isOpenTripletFor_arm_iff).mpr ⟨hji, Or.inr fun hl' ↦ ?_⟩, hlt⟩
      have hlt_lam := lam.armRank_lt_iff.mp hlt
      rw [((exists_locked_of_mem_boundaryAdmissible hP hM).2 j i i' hji |> fun hl ↦
        (hlock (i, j) hl.2).2), (hlock (i', j) hl').2] at hlt_lam
      exact lt_asymm (θ.armRank_lt_iff.mp (hθc.2 j i i' hji)) hlt_lam
    · obtain ⟨i, j, j', hij, hnot_lt⟩ : ∃ i j j',
          userStrictPref P.1 i j j' ∧ ¬ @LT.lt (Fin K) (lam.userRank i).toLT j' j := by
        by_contra h; push Not at h; exact huser h
      have hlt : @LT.lt (Fin K) (lam.userRank i).toLT j j' := @lt_of_le_of_ne _
        (lam.userRank i).toPartialOrder j j' ((@not_lt _ (lam.userRank i) j' j).mp hnot_lt)
        (((isPartialRank_iff.mp hP_adm.1).1 i).ne_of_transGen ((userStrictPref_def _ _ _ _).mp hij))
      refine ⟨.user i j j', (isOpenTripletFor_user_iff).mpr ⟨hij, Or.inr fun hl' ↦ ?_⟩, hlt⟩
      have hlt_lam := lam.userRank_lt_iff.mp hlt
      rw [((exists_locked_of_mem_boundaryAdmissible hP hM).1 i j j' hij |> fun hl ↦
        (hlock (i, j) hl.2).1), (hlock (i, j') hl').1] at hlt_lam
      exact lt_asymm (θ.userRank_lt_iff.mp (hθc.1 i j j' hij)) hlt_lam
  · intro hmem; obtain ⟨P, hP_adm, hlam_P⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨P₀, hP₀, _, _, hsub⟩ := exists_boundaryAdmissible_le θ hP_adm
    have hlam_comp := (isCompatibleFullRank_iff
      ((isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP₀.1)).1).mp
      ((mem_compatibleFullRanks_iff).mp (hsub hlam_P))
    obtain ⟨o, ho, hrev⟩ := hrev P₀ hP₀
    cases o with
    | user i j j' =>
      exact @lt_asymm _ (lam.userRank i).toPreorder _ _
        (hlam_comp.1 i j j' ((isOpenTripletFor_user_iff).mp ho).1) hrev
    | arm j i i' =>
      exact @lt_asymm _ (lam.armRank j).toPreorder _ _
        (hlam_comp.2 j i i' ((isOpenTripletFor_arm_iff).mp ho).1) hrev

/-- **Corollary 4 (`\label{corr:wide_sub_log}`, `appendix_lower_v2.tex:75–77`,
`proof_app_lower.tex:78–87`)**: if there exists `P ∈ boundaryAdmissibleRanks θ` containing no
`θ`-open triplet, then `badParamsEq5 θ = ∅`, `badParams θ = ∅`, `primalLowerVal θ = 0`, and there
exists a policy `π` uniformly good on `Θ` achieving `O_θ(1)` expected binary stable regret at `θ`.
-/
theorem corr_wide_sub_log {N K : ℕ} (hNK : N ≤ K) (θ : BanditParams N K) (hθ : θ.isInterior)
    (hP : ∃ P ∈ boundaryAdmissibleRanks θ, ∀ o, ¬ IsOpenTripletFor θ P.1 P.2 o) :
    badParamsEq5 θ = ∅ ∧ badParams θ = ∅ ∧ primalLowerVal θ = 0 ∧
      ∃ π : Policy N K, IsUniformlyGood π ∧
        (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  obtain ⟨P, hP_mem, hno⟩ := hP
  have h5 : badParamsEq5 θ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦
    let ⟨o, ho, _⟩ := ((lemm_lambda_decomp θ lam).mp hlam).2 P hP_mem; hno o ho
  have hb : badParams θ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun lam hlam ↦
    (h5 ▸ badParams_subset_badParamsEq5 θ hlam : lam ∈ (∅ : Set _))
  have hval : primalLowerVal θ = 0 := le_antisymm
    (by simpa using primalLowerVal_le_of_isFeasibleLower (isFeasibleLower_iff_matchKL.mpr
      ⟨fun _ ↦ le_rfl, fun lam hlam ↦
        (Set.notMem_empty lam (hb ▸ (mem_badParamsAC_iff.mp hlam).1)).elim⟩))
    (primalLowerVal_nonneg θ)
  obtain ⟨M₀, hM₀⟩ :=
    ((isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP_mem.1)).2.2
  have hlocked :
      (∀ i j j', userStrictPref P.1 i j j' →
        (i, j) ∈ lockedPairs θ ∧ (i, j') ∈ lockedPairs θ) ∧
      (∀ j i i', armStrictPref P.2 j i i' →
        (i, j) ∈ lockedPairs θ ∧ (i', j) ∈ lockedPairs θ) := by
    refine ⟨fun i j j' hij ↦ ?_, fun j i i' hji ↦ ?_⟩
    · have hnot := hno (.user i j j'); rw [isOpenTripletFor_user_iff] at hnot
      by_contra hmiss; apply hnot; refine ⟨hij, ?_⟩
      by_contra hboth; push Not at hboth; exact hmiss hboth
    · have hnot := hno (.arm j i i'); rw [isOpenTripletFor_arm_iff] at hnot
      by_contra hmiss; apply hnot; refine ⟨hji, ?_⟩
      by_contra hboth; push Not at hboth; exact hmiss hboth
  exact ⟨h5, hb, hval,
    exists_uniformlyGood_O1_of_all_locked_partialRank hNK θ hθ P hP_mem.1 hM₀ hlocked⟩

end LemmaD2

section CoversAndLemmaE2

/-- Pairwise non-locked support `D_C` touched by triplets in a cover `C`
(`appendix_lower_v2.tex:96`). -/
def coverSupport {N K : ℕ} (θ : BanditParams N K) (C : Finset (OpenTriplet N K)) :
    Set (Fin N × Fin K) := {p | p ∉ lockedPairs θ ∧ ∃ o ∈ C, match o with
      | .user i j j' => p = (i, j) ∨ p = (i, j')
      | .arm j i i' => p = (i, j) ∨ p = (i', j)}

theorem coverSupport_def {N K : ℕ} (θ : BanditParams N K) (C : Finset (OpenTriplet N K)) :
    coverSupport θ C = {p | p ∉ lockedPairs θ ∧ ∃ o ∈ C, match o with
      | .user i j j' => p = (i, j) ∨ p = (i, j')
      | .arm j i i' => p = (i, j) ∨ p = (i', j)} := by rfl

theorem mem_coverSupport_iff {N K : ℕ} {θ : BanditParams N K} {C : Finset (OpenTriplet N K)}
    {p : Fin N × Fin K} : p ∈ coverSupport θ C ↔ p ∉ lockedPairs θ ∧ ∃ o ∈ C, match o with
      | .user i j j' => p = (i, j) ∨ p = (i, j')
      | .arm j i i' => p = (i, j) ∨ p = (i', j) := by rfl

/-- Cover realization set `Λ_C` (Definition 11, Eqs. (8)–(10) and `appendix_lower_v2.tex:89–96`):
interior parameters preserving all locked means and all coordinates outside `D_C`, while strictly
reversing every triplet in `C`. -/
def coverRealizeSet {N K : ℕ} (θ : BanditParams N K)
    (C : Finset (OpenTriplet N K)) : Set (BanditParams N K) :=
  {lam | lam.isInterior ∧
    (∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1) ∧
    (∀ o ∈ C, ReversesTriplet lam o) ∧
    (∀ i j, (i, j) ∉ coverSupport θ C → lam.μ i j = θ.μ i j ∧ lam.γ j i = θ.γ j i)}

theorem coverRealizeSet_def {N K : ℕ} (θ : BanditParams N K)
    (C : Finset (OpenTriplet N K)) : coverRealizeSet θ C =
      {lam | lam.isInterior ∧
        (∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1) ∧
        (∀ o ∈ C, ReversesTriplet lam o) ∧
        (∀ i j, (i, j) ∉ coverSupport θ C → lam.μ i j = θ.μ i j ∧ lam.γ j i = θ.γ j i)} := by rfl

theorem mem_coverRealizeSet_iff {N K : ℕ} {θ : BanditParams N K}
    {C : Finset (OpenTriplet N K)} {lam : BanditParams N K} : lam ∈ coverRealizeSet θ C ↔
      lam.isInterior ∧
      (∀ p ∈ lockedPairs θ, lam.μ p.1 p.2 = θ.μ p.1 p.2 ∧ lam.γ p.2 p.1 = θ.γ p.2 p.1) ∧
      (∀ o ∈ C, ReversesTriplet lam o) ∧
      (∀ i j, (i, j) ∉ coverSupport θ C → lam.μ i j = θ.μ i j ∧ lam.γ j i = θ.γ j i) := by rfl

/-- Minimal cover predicate `C ∈ Cover(θ)` (Definition 11, `appendix_lower_v2.tex:83–94`). -/
def IsMinimalCover {N K : ℕ} (θ : BanditParams N K)
    (C : Finset (OpenTriplet N K)) : Prop :=
  (∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C, IsOpenTripletFor θ P.1 P.2 o) ∧
  (∀ C' ⊂ C, ¬ ∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C', IsOpenTripletFor θ P.1 P.2 o) ∧
  (coverRealizeSet θ C).Nonempty

theorem isMinimalCover_def {N K : ℕ} (θ : BanditParams N K) (C : Finset (OpenTriplet N K)) :
    IsMinimalCover θ C =
      ((∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C, IsOpenTripletFor θ P.1 P.2 o) ∧
      (∀ C' ⊂ C, ¬ ∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C', IsOpenTripletFor θ P.1 P.2 o) ∧
      (coverRealizeSet θ C).Nonempty) := by rfl

theorem isMinimalCover_iff {N K : ℕ} {θ : BanditParams N K}
    {C : Finset (OpenTriplet N K)} : IsMinimalCover θ C ↔
      (∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C, IsOpenTripletFor θ P.1 P.2 o) ∧
      (∀ C' ⊂ C, ¬ ∀ P ∈ boundaryAdmissibleRanks θ, ∃ o ∈ C', IsOpenTripletFor θ P.1 P.2 o) ∧
      (coverRealizeSet θ C).Nonempty := by rfl

/-- In any minimal cover `C`, every triplet `o ∈ C` is `θ`-open for some `P ∈ B(θ)`, hence has
its higher entry locked and its lower entry non-locked. -/
theorem mem_locked_and_not_mem_of_isMinimalCover {N K : ℕ} {θ : BanditParams N K}
    {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C) {o : OpenTriplet N K} (ho : o ∈ C) :
    (∃ P ∈ boundaryAdmissibleRanks θ, IsOpenTripletFor θ P.1 P.2 o) ∧ match o with
    | .user i j j' => (i, j) ∈ lockedPairs θ ∧ (i, j') ∉ lockedPairs θ
    | .arm j i i' => (i, j) ∈ lockedPairs θ ∧ (i', j) ∉ lockedPairs θ := by classical
  have hex : ∃ P ∈ boundaryAdmissibleRanks θ, IsOpenTripletFor θ P.1 P.2 o := by
    by_contra hno; push Not at hno
    refine hC.2.1 (C.erase o) (Finset.erase_ssubset ho) fun P hP ↦ ?_
    obtain ⟨o', ho', hopen⟩ := hC.1 P hP
    exact ⟨o', Finset.mem_erase.mpr ⟨fun h ↦ hno P hP (h ▸ hopen), ho'⟩, hopen⟩
  obtain ⟨P, hP, hopen⟩ := hex; refine ⟨⟨P, hP, hopen⟩, ?_⟩
  have hst := openTriplet_locked_endpoint_of_mem_boundaryAdmissible hP hopen
  cases o <;> exact hst

/-- Any `lam ∈ Λ_C` for a minimal cover `C` lies in `badParamsEq5 θ`. -/
theorem mem_badParamsEq5_of_mem_coverRealizeSet {N K : ℕ} {θ : BanditParams N K}
    {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C)
    {lam : BanditParams N K} (hlam : lam ∈ coverRealizeSet θ C) : lam ∈ badParamsEq5 θ := by
  rw [lemm_lambda_decomp]; refine ⟨hlam.2.1, fun P hP ↦ ?_⟩
  obtain ⟨o, hoC, hoP⟩ := hC.1 P hP
  exact ⟨o, hoP, hlam.2.2.1 o hoC⟩

/-- Any `lam ∈ Λ_C` for a minimal cover `C` lies in `badParamsEq5AC θ`. -/
theorem mem_badParamsEq5AC_of_mem_coverRealizeSet {N K : ℕ} {θ : BanditParams N K}
    {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C)
    {lam : BanditParams N K} (hlam : lam ∈ coverRealizeSet θ C) : lam ∈ badParamsEq5AC θ := by
  refine (mem_badParamsEq5AC_iff).mpr
    ⟨mem_badParamsEq5_of_mem_coverRealizeSet hC hlam, fun i j ↦ ?_⟩
  have hli := (BanditParams.isInterior_iff lam).mp hlam.1 i j
  exact (pairKL_def θ lam i j ▸ ENNReal.add_ne_top).mpr
    ⟨binaryKL_ne_top_of_pos_of_lt_one _ hli.1.1 hli.1.2,
     binaryKL_ne_top_of_pos_of_lt_one _ hli.2.1 hli.2.2⟩

/-- Worst-case matching KL divergence `max_{M ∉ Stable(θ)} kl(θ, lam; M)`. -/
noncomputable def worstNonStableKL {N K : ℕ} (θ lam : BanditParams N K) : ℝ :=
  sSup ((fun M ↦ matchKLReal θ lam M) '' {M : Fin N ≃. Fin K | M ∉ θ.stableMatchings})

theorem worstNonStableKL_def {N K : ℕ} (θ lam : BanditParams N K) :
    worstNonStableKL θ lam =
      sSup ((fun M ↦ matchKLReal θ lam M) '' {M : Fin N ≃. Fin K | M ∉ θ.stableMatchings}) :=
  by rfl

/-- Variational cover KL divergence `kl(θ, C)` (Eq. (12), `\label{eq:kl_theta_c}`,
`appendix_lower_v2.tex:104`). -/
noncomputable def coverKL {N K : ℕ} (θ : BanditParams N K)
    (C : Finset (OpenTriplet N K)) : ℝ :=
  sInf ((fun lam ↦ worstNonStableKL θ lam) '' coverRealizeSet θ C)

theorem coverKL_def {N K : ℕ} (θ : BanditParams N K) (C : Finset (OpenTriplet N K)) :
    coverKL θ C = sInf ((fun lam ↦ worstNonStableKL θ lam) '' coverRealizeSet θ C) := by rfl

private lemma bddAbove_matchKLReal_nonStable {N K : ℕ} (θ lam : BanditParams N K) :
    BddAbove ((fun M ↦ matchKLReal θ lam M) '' {M : Fin N ≃. Fin K | M ∉ θ.stableMatchings}) :=
  have : Finite (Fin N ≃. Fin K) := finite_pequiv (Fin N) (Fin K)
  ((Set.toFinite _).image _).bddAbove

private lemma matchKLReal_le_worstNonStableKL {N K : ℕ} {θ lam : BanditParams N K}
    {M : Fin N ≃. Fin K} (hM : M ∉ θ.stableMatchings) :
    matchKLReal θ lam M ≤ worstNonStableKL θ lam :=
  le_csSup (bddAbove_matchKLReal_nonStable θ lam) (Set.mem_image_of_mem _ hM)

private lemma exists_unlocked_pair_gap_of_isMinimalCover {N K : ℕ} {θ : BanditParams N K}
    (hθ : θ.isInterior) {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C) :
    ∃ (i₀ : Fin N) (j₀ : Fin K) (d : ℝ), 0 < d ∧ (i₀, j₀) ∉ lockedPairs θ ∧
      ∀ lam ∈ coverRealizeSet θ C, d ≤ matchKLReal θ lam (PEquiv.single i₀ j₀) := by
  obtain ⟨P₀, hP₀⟩ := nonempty_boundaryAdmissibleRanks θ
  obtain ⟨o, hoC, _⟩ := hC.1 P₀ hP₀
  obtain ⟨⟨P, hP, hopen⟩, hst⟩ := mem_locked_and_not_mem_of_isMinimalCover hC hoC
  have hPa := isAdmissiblePartialRank_iff.mp (mem_admissiblePartialRanks_iff.mp hP.1)
  have hθc := (isCompatibleFullRank_iff hPa.1).mp (mem_compatibleFullRanks_iff.mp hPa.2.1)
  have hmatch (i₀ : Fin N) (j₀ : Fin K) (lam : BanditParams N K) :
      matchKLReal θ lam (PEquiv.single i₀ j₀) = pairKLReal θ lam i₀ j₀ := by
    rw [matchKLReal_def, Finset.sum_eq_single i₀
      (fun i _ hne ↦ by simp [PEquiv.single, hne])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp
  cases o with
  | user i j₁ j₂ =>
    have hlt : (θ.μ i j₂ : ℝ) < (θ.μ i j₁ : ℝ) := θ.userRank_lt_iff.mp
      (hθc.1 i j₁ j₂ ((isOpenTripletFor_user_iff).mp hopen).1)
    let gap : ℝ := (θ.μ i j₁ : ℝ) - (θ.μ i j₂ : ℝ)
    have hgap : 0 < gap := sub_pos.mpr hlt
    refine ⟨i, j₂, 2 * gap ^ 2, by positivity, hst.2, fun lam hlam ↦ ?_⟩
    have hli := (BanditParams.isInterior_iff lam).mp hlam.1 i j₂
    have hθi := (BanditParams.isInterior_iff θ).mp hθ i j₂
    have hlock_eq : (lam.μ i j₁ : ℝ) = (θ.μ i j₁ : ℝ) :=
      congrArg Subtype.val (hlam.2.1 (i, j₁) hst.1).1
    have hrev : (lam.μ i j₁ : ℝ) < (lam.μ i j₂ : ℝ) :=
      reversesTriplet_user_iff.mp (hlam.2.2.1 (.user i j₁ j₂) hoC)
    have hsq : gap ^ 2 ≤ ((θ.μ i j₂ : ℝ) - (lam.μ i j₂ : ℝ)) ^ 2 := by
      have h1 : gap < (lam.μ i j₂ : ℝ) - (θ.μ i j₂ : ℝ) := by dsimp [gap]; linarith
      nlinarith
    have hkl_u := two_mul_sq_sub_le_binaryKLDiv (θ.μ i j₂) (lam.μ i j₂)
      (binaryKL_ne_top_of_pos_of_lt_one _ hli.1.1 hli.1.2)
    have hkl_a : 0 ≤ binaryKLDiv (θ.γ j₂ i : ℝ) (lam.γ j₂ i : ℝ) :=
      binaryKLDiv_nonneg ⟨hθi.2.1.le, hθi.2.2.le⟩ hli.2
    rw [hmatch, pairKLReal_def]; linarith
  | arm j i₁ i₂ =>
    have hlt : (θ.γ j i₂ : ℝ) < (θ.γ j i₁ : ℝ) := θ.armRank_lt_iff.mp
      (hθc.2 j i₁ i₂ ((isOpenTripletFor_arm_iff).mp hopen).1)
    let gap : ℝ := (θ.γ j i₁ : ℝ) - (θ.γ j i₂ : ℝ)
    have hgap : 0 < gap := sub_pos.mpr hlt
    refine ⟨i₂, j, 2 * gap ^ 2, by positivity, hst.2, fun lam hlam ↦ ?_⟩
    have hli := (BanditParams.isInterior_iff lam).mp hlam.1 i₂ j
    have hθi := (BanditParams.isInterior_iff θ).mp hθ i₂ j
    have hlock_eq : (lam.γ j i₁ : ℝ) = (θ.γ j i₁ : ℝ) :=
      congrArg Subtype.val (hlam.2.1 (i₁, j) hst.1).2
    have hrev : (lam.γ j i₁ : ℝ) < (lam.γ j i₂ : ℝ) :=
      reversesTriplet_arm_iff.mp (hlam.2.2.1 (.arm j i₁ i₂) hoC)
    have hsq : gap ^ 2 ≤ ((θ.γ j i₂ : ℝ) - (lam.γ j i₂ : ℝ)) ^ 2 := by
      have h1 : gap < (lam.γ j i₂ : ℝ) - (θ.γ j i₂ : ℝ) := by dsimp [gap]; linarith
      nlinarith
    have hkl_a := two_mul_sq_sub_le_binaryKLDiv (θ.γ j i₂) (lam.γ j i₂)
      (binaryKL_ne_top_of_pos_of_lt_one _ hli.2.1 hli.2.2)
    have hkl_u : 0 ≤ binaryKLDiv (θ.μ i₂ j : ℝ) (lam.μ i₂ j : ℝ) :=
      binaryKLDiv_nonneg ⟨hθi.1.1.le, hθi.1.2.le⟩ hli.1
    rw [hmatch, pairKLReal_def]; linarith

/-- Every minimal cover `C` of an interior instance `θ` has strictly positive `coverKL θ C`
(`appendix_lower_v2.tex:106`). -/
theorem coverKL_pos_of_isMinimalCover {N K : ℕ} {θ : BanditParams N K} (hθ : θ.isInterior)
    {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C) : 0 < coverKL θ C := by
  obtain ⟨i₀, j₀, d, hd, hnl, hkl_ge⟩ := exists_unlocked_pair_gap_of_isMinimalCover hθ hC
  have hM_not : PEquiv.single i₀ j₀ ∉ θ.stableMatchings := fun hM ↦
    hnl ((mem_lockedPairs_iff).mpr ⟨PEquiv.single i₀ j₀, hM, by simp⟩)
  refine lt_of_lt_of_le hd (le_csInf (hC.2.2.image _) fun y hy ↦ ?_)
  obtain ⟨lam, hlam, rfl⟩ := hy
  exact (hkl_ge lam hlam).trans (matchKLReal_le_worstNonStableKL hM_not)

/-- **Lemma 13.3 (`\label{lemm:opt_lambda_c}`, `proof_app_lower.tex:49–52`)**: for every interior
`θ`, minimal cover `C`, and `δ > 0`, there exists `lam ∈ coverRealizeSet θ C ∩ badParamsEq5AC θ`
preserving all coordinates outside `coverSupport θ C` with worst-case non-stable KL at most
`coverKL θ C + δ`. -/
theorem lemm_opt_lambda_c {N K : ℕ} {θ : BanditParams N K} (hθ : θ.isInterior)
    {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam ∈ coverRealizeSet θ C, lam ∈ badParamsEq5AC θ ∧
      (∀ i j, (i, j) ∉ coverSupport θ C → lam.μ i j = θ.μ i j ∧ lam.γ j i = θ.γ j i) ∧
      ∀ M ∉ θ.stableMatchings, matchKLReal θ lam M ≤ coverKL θ C + δ := by
  obtain ⟨i₀, j₀, _, hd, hnl, hkl_ge⟩ := exists_unlocked_pair_gap_of_isMinimalCover hθ hC
  have hM_not : PEquiv.single i₀ j₀ ∉ θ.stableMatchings := fun hM ↦
    hnl ((mem_lockedPairs_iff).mpr ⟨PEquiv.single i₀ j₀, hM, by simp⟩)
  have hbdd : BddBelow ((fun lam ↦ worstNonStableKL θ lam) '' coverRealizeSet θ C) :=
    ⟨0, fun y ⟨lam, hlam, hy⟩ ↦ hy ▸
      ((hd.le.trans (hkl_ge lam hlam)).trans (matchKLReal_le_worstNonStableKL hM_not))⟩
  obtain ⟨y, ⟨lam, hlam, rfl⟩, hylt⟩ :=
    exists_lt_of_csInf_lt (hC.2.2.image _) (lt_add_of_pos_right (coverKL θ C) hδ)
  exact ⟨lam, hlam, mem_badParamsEq5AC_of_mem_coverRealizeSet hC hlam, hlam.2.2.2,
    fun M hM ↦ (matchKLReal_le_worstNonStableKL hM).trans hylt.le⟩

end CoversAndLemmaE2

section DualLowerAndFinal

/-- Exclusive cover group predicate `G ∈ CG(θ)` (Definition 12, `\label{def:cover_group}`,
`appendix_lower_v2.tex:98–100`): every `C ∈ G` is a minimal cover and every matching intersects
`coverSupport θ C` for at most one `C ∈ G`. -/
def IsMatchingDisjointCoverGroup {N K : ℕ} (θ : BanditParams N K)
    (G : Finset (Finset (OpenTriplet N K))) : Prop :=
  (∀ C ∈ G, IsMinimalCover θ C) ∧
  ∀ M : Fin N ≃. Fin K, ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ →
    (∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₁) →
    ¬ ∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₂

theorem isMatchingDisjointCoverGroup_def {N K : ℕ} (θ : BanditParams N K)
    (G : Finset (Finset (OpenTriplet N K))) :
    IsMatchingDisjointCoverGroup θ G =
      ((∀ C ∈ G, IsMinimalCover θ C) ∧
      ∀ M : Fin N ≃. Fin K, ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ →
        (∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₁) →
        ¬ ∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₂) := by rfl

theorem isMatchingDisjointCoverGroup_iff {N K : ℕ} {θ : BanditParams N K}
    {G : Finset (Finset (OpenTriplet N K))} :
    IsMatchingDisjointCoverGroup θ G ↔
      (∀ C ∈ G, IsMinimalCover θ C) ∧
      ∀ M : Fin N ≃. Fin K, ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ →
        (∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₁) →
        ¬ ∃ i j, M i = some j ∧ (i, j) ∈ coverSupport θ C₂ := by rfl

/-- Pairwise characterization of exclusive cover groups (`appendix_lower_v2.tex:99`): distinct
covers `C₁, C₂ ∈ G` have disjoint non-locked supports `D_{C₁}, D_{C₂}` and every edge in
`D_{C₁}` shares a user or arm endpoint with every edge in `D_{C₂}`. -/
theorem isMatchingDisjointCoverGroup_iff_pairwise {N K : ℕ} {θ : BanditParams N K}
    {G : Finset (Finset (OpenTriplet N K))} :
    IsMatchingDisjointCoverGroup θ G ↔
      (∀ C ∈ G, IsMinimalCover θ C) ∧
      ∀ C₁ ∈ G, ∀ C₂ ∈ G, C₁ ≠ C₂ →
        Disjoint (coverSupport θ C₁) (coverSupport θ C₂) ∧
        ∀ e₁ ∈ coverSupport θ C₁, ∀ e₂ ∈ coverSupport θ C₂, e₁.1 = e₂.1 ∨ e₁.2 = e₂.2 := by
  refine and_congr_right fun _ ↦ ⟨fun h C₁ hC₁ C₂ hC₂ hne ↦ ?_,
    fun h M C₁ hC₁ C₂ hC₂ hne ⟨i₁, j₁, hM₁, he₁⟩ ⟨i₂, j₂, hM₂, he₂⟩ ↦ ?_⟩
  · refine ⟨Set.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ ?_,
      fun ⟨i₁, j₁⟩ he₁ ⟨i₂, j₂⟩ he₂ ↦ ?_⟩
    · exact h (PEquiv.single i j) C₁ hC₁ C₂ hC₂ hne ⟨i, j, by simp, h1⟩ ⟨i, j, by simp, h2⟩
    · by_contra hno; push Not at hno; rcases hno with ⟨hni, hnj⟩
      let M : Fin N ≃. Fin K :=
        { toFun := fun i ↦ if i = i₁ then some j₁ else if i = i₂ then some j₂ else none
          invFun := fun j ↦ if j = j₁ then some i₁ else if j = j₂ then some i₂ else none
          inv := fun i j ↦ by
            by_cases hi1 : i = i₁ <;> by_cases hi2 : i = i₂ <;>
              by_cases hj1 : j = j₁ <;> by_cases hj2 : j = j₂ <;>
              simp_all [hni.symm, hnj.symm, eq_comm] }
      exact h M C₁ hC₁ C₂ hC₂ hne
        ⟨i₁, j₁, by simp [M], he₁⟩ ⟨i₂, j₂, by simp [M, hni.symm], he₂⟩
  · obtain ⟨hdisj, hshare⟩ := h C₁ hC₁ C₂ hC₂ hne
    rcases hshare (i₁, j₁) he₁ (i₂, j₂) he₂ with hi | hj
    · dsimp only at hi; subst hi
      have hj : j₁ = j₂ := Option.some.inj (hM₁.symm.trans hM₂)
      subst hj; exact Set.disjoint_left.mp hdisj he₁ he₂
    · dsimp only at hj; subst hj
      rw [← M.eq_some_iff] at hM₁ hM₂
      have hi : i₁ = i₂ := Option.some.inj (hM₁.symm.trans hM₂)
      subst hi; exact Set.disjoint_left.mp hdisj he₁ he₂

/-- **Theorem 12.3, Part 1 (`\label{thm:centralized_lower_final}`,
`appendix_lower_v2.tex:109–113`)**: any finite-support nonnegative dual allocation on
`⋃ C ∈ Cover(θ), Λ_C` satisfying the matching KL inequalities yields a valid lower bound on
`primalLowerVal θ`. -/
theorem thm_centralized_lower_final_part1 {N K : ℕ} {θ : BanditParams N K} (_hθ : θ.isInterior)
    (ι : BanditParams N K → ℝ) (S : Finset (BanditParams N K))
    (hS : ∀ lam ∈ S, ∃ C, IsMinimalCover θ C ∧ lam ∈ coverRealizeSet θ C)
    (hι_nn : ∀ lam, 0 ≤ ι lam)
    (hι_dual : ∀ M ∉ θ.stableMatchings, ∑ lam ∈ S, ι lam * matchKLReal θ lam M ≤ 1) :
    ∑ lam ∈ S, ι lam ≤ primalLowerVal θ := by
  rw [primalLowerVal_eq_primalLowerValEq5]
  refine le_primalLowerValEq5_of_forall fun η hη ↦ ?_; classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  have hη_match := isFeasibleLowerEq5_iff_matchKL.mp hη; rw [(hasSum_fintype _).tsum_eq]
  calc ∑ lam ∈ S, ι lam
      ≤ ∑ lam ∈ S, ι lam *
          ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M * matchKLReal θ lam M :=
        Finset.sum_le_sum fun lam hlam ↦ (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left
          (by obtain ⟨C, hC, hmem⟩ := hS lam hlam
              have hle := hη_match.2 lam (mem_badParamsEq5AC_of_mem_coverRealizeSet hC hmem)
              rwa [(hasSum_fintype _).tsum_eq] at hle) (hι_nn lam))
    _ = ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M *
          ∑ lam ∈ S, ι lam * matchKLReal θ lam M := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M := Finset.sum_le_sum fun M _ ↦ by
        by_cases hM : M ∈ θ.stableMatchings
        · simp [hM]
        · rw [Set.indicator_of_mem hM]; exact mul_le_of_le_one_right (hη_match.1 M) (hι_dual M hM)

/-- **Lemma 13.2 (`\label{lemm:dual_lower}`, `proof_app_lower.tex:43–46`)**: finite family of
mutually matching-exclusive alternatives in `badParamsEq5AC θ` bounded by `cap l` yields
`∑ l ∈ G, (cap l)⁻¹ ≤ primalLowerVal θ`. -/
theorem lemm_dual_lower {N K : ℕ} (θ : BanditParams N K) {ι : Type*}
    (G : Finset ι) (lam : ι → BanditParams N K) (cap : ι → ℝ)
    (hlam_mem : ∀ l ∈ G, lam l ∈ badParamsEq5AC θ) (hcap_pos : ∀ l ∈ G, 0 < cap l)
    (hcap_ge : ∀ l ∈ G, ∀ M ∉ θ.stableMatchings, matchKLReal θ (lam l) M ≤ cap l)
    (hmdisj : ∀ M ∉ θ.stableMatchings, ∀ l₁ ∈ G, ∀ l₂ ∈ G, l₁ ≠ l₂ →
      0 < matchKLReal θ (lam l₁) M → matchKLReal θ (lam l₂) M = 0) :
    ∑ l ∈ G, (cap l)⁻¹ ≤ primalLowerVal θ := by
  rw [primalLowerVal_eq_primalLowerValEq5]
  refine le_primalLowerValEq5_of_forall fun η hη ↦ ?_; classical
  have : Fintype (Fin N ≃. Fin K) := fintypePEquiv N K
  have hη_match := isFeasibleLowerEq5_iff_matchKL.mp hη; rw [(hasSum_fintype _).tsum_eq]
  calc ∑ l ∈ G, (cap l)⁻¹
      ≤ ∑ l ∈ G, ∑ M : Fin N ≃. Fin K,
          (θ.stableMatchingsᶜ).indicator η M * (matchKLReal θ (lam l) M / cap l) :=
        Finset.sum_le_sum fun l hl ↦ by
          have hfeas := hη_match.2 (lam l) (hlam_mem l hl); rw [(hasSum_fintype _).tsum_eq] at hfeas
          have hdiv := div_le_div_of_nonneg_right hfeas (hcap_pos l hl).le
          rw [one_div, Finset.sum_div] at hdiv
          exact hdiv.trans_eq (Finset.sum_congr rfl fun M _ ↦ by ring)
    _ = ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M *
          ∑ l ∈ G, matchKLReal θ (lam l) M / cap l := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun M _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ M : Fin N ≃. Fin K, (θ.stableMatchingsᶜ).indicator η M := Finset.sum_le_sum fun M _ ↦ by
        by_cases hM : M ∈ θ.stableMatchings
        · simp [hM]
        · rw [Set.indicator_of_mem hM]; refine mul_le_of_le_one_right (hη_match.1 M) ?_
          by_cases hex : ∃ l₀ ∈ G, 0 < matchKLReal θ (lam l₀) M
          · obtain ⟨l₀, hl₀, hpos⟩ := hex
            rw [Finset.sum_eq_single l₀
              (fun l hl hne ↦ by rw [hmdisj M hM l₀ hl₀ l hl hne.symm hpos, zero_div])
              (fun hn ↦ absurd hl₀ hn)]
            exact div_le_one_of_le₀ (hcap_ge l₀ hl₀ M hM) (hcap_pos l₀ hl₀).le
          · push Not at hex; exact (Finset.sum_nonpos fun l hl ↦
              div_nonpos_of_nonpos_of_nonneg (hex l hl) (hcap_pos l hl).le).trans zero_le_one

/-- **Theorem 12.3, Part 2 (`\label{thm:centralized_lower_final}`,
`appendix_lower_v2.tex:115–119`)**: for any interior `θ` and exclusive cover group
`G ∈ CG(θ)`, `∑ C ∈ G, (coverKL θ C)⁻¹ ≤ primalLowerVal θ`. -/
theorem thm_centralized_lower_final {N K : ℕ} {θ : BanditParams N K} (hθ : θ.isInterior)
    {G : Finset (Finset (OpenTriplet N K))} (hG : IsMatchingDisjointCoverGroup θ G) :
    ∑ C ∈ G, (coverKL θ C)⁻¹ ≤ primalLowerVal θ := by
  have hkl_pos : ∀ C ∈ G, 0 < coverKL θ C := fun C hC ↦
    coverKL_pos_of_isMinimalCover hθ (hG.1 C hC)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ₀ := min 1 (δ / ((G.card : ℝ) + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos hδ (by positivity))
  choose cap hcap_pos hcap_inv lam hlam_mem hlam_supp hlam_le using
    fun C : {C // C ∈ G} ↦ show ∃ d > 0, (coverKL θ C.1)⁻¹ - δ₀ ≤ d⁻¹ ∧
        ∃ lam ∈ badParamsEq5AC θ,
          (∀ i j, (i, j) ∉ coverSupport θ C.1 → lam.μ i j = θ.μ i j ∧ lam.γ j i = θ.γ j i) ∧
          ∀ M ∉ θ.stableMatchings, matchKLReal θ lam M ≤ d from by
      have hck := hkl_pos C.1 C.2; let η := coverKL θ C.1 * (coverKL θ C.1 * δ₀ / 2)
      have hη : 0 < η := by positivity
      obtain ⟨lam, _, hmem, hsupp, hkl_le⟩ := lemm_opt_lambda_c hθ (hG.1 C.1 C.2) hη
      refine ⟨coverKL θ C.1 + η, by positivity, ?_, lam, hmem, hsupp, hkl_le⟩
      rw [sub_le_comm, show (coverKL θ C.1)⁻¹ - (coverKL θ C.1 + η)⁻¹ =
          η / (coverKL θ C.1 * (coverKL θ C.1 + η)) by
            field_simp [hck.ne', (add_pos hck hη).ne']; ring,
          div_le_iff₀ (mul_pos hck (add_pos hck hη))]
      have h1 : η ≤ coverKL θ C.1 * coverKL θ C.1 * δ₀ := by dsimp [η]; nlinarith [mul_pos hck hck]
      nlinarith [mul_pos hck hη]
  have hm0 (C : {C // C ∈ G}) {M : Fin N ≃. Fin K}
      (hno : ∀ i j, M i = some j → (i, j) ∉ coverSupport θ C.1) : matchKLReal θ (lam C) M = 0 := by
    rw [matchKLReal_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    cases hMi : M i with
    | none => rfl | some j => simp [pairKLReal_def, hlam_supp C i j (hno i j hMi)]
  have hsum_le : ∑ C ∈ G, ((coverKL θ C)⁻¹ - δ₀) ≤ primalLowerVal θ :=
    (Finset.sum_attach G fun C ↦ (coverKL θ C)⁻¹ - δ₀).symm.trans_le
      ((Finset.sum_le_sum fun C _ ↦ hcap_inv C).trans (lemm_dual_lower θ G.attach lam cap
        (fun C _ ↦ hlam_mem C) (fun C _ ↦ hcap_pos C) (fun C _ M hM ↦ hlam_le C M hM)
        fun M _ C₁ _ C₂ _ hne hpos ↦ hm0 C₂ fun i j hMi hc ↦
          hG.2 M C₁.1 C₁.2 C₂.1 C₂.2 (fun h ↦ hne (Subtype.ext h))
            (by by_contra hno; push Not at hno; linarith [hm0 C₁ hno]) ⟨i, j, hMi, hc⟩))
  have hδ_sum : ∑ _C ∈ G, δ₀ ≤ δ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (δ / ((G.card : ℝ) + 1)))
      (Nat.cast_nonneg G.card)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (G.card : ℝ) + 1)]; linarith
  rw [Finset.sum_sub_distrib] at hsum_le; linarith

/-- Specialization of `thm_centralized_lower_final` to a single minimal cover `C`. -/
theorem thm_centralized_lower_final_single_cover {N K : ℕ} {θ : BanditParams N K}
    (hθ : θ.isInterior) {C : Finset (OpenTriplet N K)} (hC : IsMinimalCover θ C) :
    (coverKL θ C)⁻¹ ≤ primalLowerVal θ :=
  (Finset.sum_singleton (fun C ↦ (coverKL θ C)⁻¹) C).symm.trans_le
    (thm_centralized_lower_final hθ (G := {C})
      ⟨fun _ hC' ↦ (Finset.mem_singleton.mp hC') ▸ hC, fun _ _ h₁ _ h₂ hne _ ↦
        absurd ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm) hne⟩)

/-- Asymptotic regret lower bound combining `thm_centralized_lower_combes_ereal` and
`thm_centralized_lower_final` (`EReal` form). -/
theorem thm_centralized_lower_final_ereal {N K : ℕ} {θ : BanditParams N K} (hθ : θ.isInterior)
    {G : Finset (Finset (OpenTriplet N K))} (hG : IsMatchingDisjointCoverGroup θ G)
    {π : Policy N K} (hgood : IsUniformlyGood π) :
    ((∑ C ∈ G, (coverKL θ C)⁻¹ : ℝ) : EReal) ≤
      Filter.liminf (fun T : ℕ ↦ (expectedBinaryRegretPolicy π θ T / Real.log T : EReal))
        atTop :=
  (EReal.coe_le_coe_iff.mpr (thm_centralized_lower_final hθ hG)).trans
    (thm_centralized_lower_combes_ereal θ hθ hgood)

/-- Asymptotic regret lower bound combining `thm_centralized_lower_combes` and
`thm_centralized_lower_final` (`ℝ` `Filter.liminf` form). -/
theorem thm_centralized_lower_final_liminf {N K : ℕ} {θ : BanditParams N K} (hθ : θ.isInterior)
    {G : Finset (Finset (OpenTriplet N K))} (hG : IsMatchingDisjointCoverGroup θ G)
    {π : Policy N K} (hgood : IsUniformlyGood π)
    (hcob : Filter.IsCoboundedUnder (fun x₁ x₂ ↦ x₂ ≤ x₁) atTop
      (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T)) :
    ∑ C ∈ G, (coverKL θ C)⁻¹ ≤
      Filter.liminf (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T / Real.log T) atTop :=
  (thm_centralized_lower_final hθ hG).trans
    (thm_centralized_lower_combes θ hθ hgood hcob)

end DualLowerAndFinal

section NonVacuityWitnesses

/-- Non-vacuity witness for `IsMinimalCover`, `IsMatchingDisjointCoverGroup`, `coverKL`, and
`thm_centralized_lower_final` on `Fin 1 × Fin 3`: an interior instance `θ` with two distinct
minimal covers `C₁ = {.user 0 0 1}` and `C₂ = {.user 0 0 2}` forming an exclusive cover group with
strictly positive `coverKL θ C₁`, `coverKL θ C₂`, and
`0 < (coverKL θ C₁)⁻¹ + (coverKL θ C₂)⁻¹ ≤ primalLowerVal θ`. -/
theorem exists_two_cover_exclusive_group_fin1_3 :
    ∃ (θ : BanditParams 1 3) (C₁ C₂ : Finset (OpenTriplet 1 3)),
      C₁ = {.user 0 0 1} ∧ C₂ = {.user 0 0 2} ∧ C₁ ≠ C₂ ∧ θ.isInterior ∧
      IsMinimalCover θ C₁ ∧ IsMinimalCover θ C₂ ∧
      IsMatchingDisjointCoverGroup θ {C₁, C₂} ∧
      0 < coverKL θ C₁ ∧ 0 < coverKL θ C₂ ∧
      0 < (coverKL θ C₁)⁻¹ + (coverKL θ C₂)⁻¹ ∧
      (coverKL θ C₁)⁻¹ + (coverKL θ C₂)⁻¹ ≤ primalLowerVal θ := by
  let vec3 (a b c : unitInterval) : Fin 3 → unitInterval
    | 0 => a
    | 1 => b
    | 2 => c
  have vec3_inj {a b c : unitInterval} (hab : (a : ℝ) ≠ b) (hac : (a : ℝ) ≠ c)
      (hbc : (b : ℝ) ≠ c) : Function.Injective (fun j ↦ (vec3 a b c j : ℝ)) := fun x y h ↦ by
    fin_cases x <;> fin_cases y <;> simp only [vec3] at h <;> first
      | rfl | exact absurd h hab | exact absurd h.symm hab
      | exact absurd h hac | exact absurd h.symm hac
      | exact absurd h hbc | exact absurd h.symm hbc
  let θ : BanditParams 1 3 :=
    { μ := fun _ ↦ vec3 p45 p12 p15, γ := fun _ _ ↦ p12
      noTies := (hasNoTies_iff).mpr ⟨fun _ ↦ vec3_inj (by norm_num [p45, p12])
        (by norm_num [p45, p15]) (by norm_num [p12, p15]), fun _ a b _ ↦ Subsingleton.elim a b⟩ }
  have hθ_int : θ.isInterior := (BanditParams.isInterior_iff θ).mpr fun i j ↦ by
    fin_cases i; fin_cases j <;> norm_num [θ, vec3, p45, p12, p15]
  let M0 : Fin 1 ≃. Fin 3 := PEquiv.single 0 0
  have hM0_mem : M0 ∈ θ.stableMatchings := by
    simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
      userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.userRank_lt_iff]
    intro i j ⟨hu, _⟩; fin_cases i; fin_cases j
    · exact lt_irrefl _ (hu 0 (by simp [M0]))
    · have := hu 0 (by simp [M0]); norm_num [θ, vec3, p45, p12] at this
    · have := hu 0 (by simp [M0]); norm_num [θ, vec3, p45, p15] at this
  have hθ_st : θ.stableMatchings = {M0} := by
    ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ (Set.mem_singleton_iff.mp hM) ▸ hM0_mem⟩
    have hM' := θ.mem_stableMatchings_iff.mp hM
    rcases Option.isSome_iff_exists.mp (by rw [isSome_eq_of_isStableMatching hM'
        (θ.mem_stableMatchings_iff.mp hM0_mem) 0]; simp [M0]) with ⟨j, hj⟩
    rw [Set.mem_singleton_iff]; fin_cases j
    · ext i; fin_cases i; simp [M0, hj]
    · exfalso; refine isStableMatching_iff.mp hM' 0 0 (isBlockingPair_iff.mpr
        ⟨userStrictlyPrefers_iff.mpr fun a ha ↦ by
          obtain rfl : a = 1 := Option.some.inj (ha.symm.trans hj)
          rw [BanditParams.userRank_lt_iff]; norm_num [θ, vec3, p45, p12],
         armStrictlyPrefers_iff.mpr fun a ha ↦ by
          cases hs : M.symm 0 with
          | none => simp [hs] at ha
          | some i0 => obtain rfl : i0 = 0 := Subsingleton.elim _ _
                       exact absurd ((M.eq_some_iff.mp hs).symm.trans hj) (by decide)⟩)
    · exfalso; refine isStableMatching_iff.mp hM' 0 0 (isBlockingPair_iff.mpr
        ⟨userStrictlyPrefers_iff.mpr fun a ha ↦ by
          obtain rfl : a = 2 := Option.some.inj (ha.symm.trans hj)
          rw [BanditParams.userRank_lt_iff]; norm_num [θ, vec3, p45, p15],
         armStrictlyPrefers_iff.mpr fun a ha ↦ by
          cases hs : M.symm 0 with
          | none => simp [hs] at ha
          | some i0 => obtain rfl : i0 = 0 := Subsingleton.elim _ _
                       exact absurd ((M.eq_some_iff.mp hs).symm.trans hj) (by decide)⟩)
  have hlock : lockedPairs θ = {(0, 0)} := by
    ext ⟨i, j⟩; simp only [mem_lockedPairs_iff, hθ_st, Set.mem_singleton_iff, exists_eq_left]
    fin_cases i; fin_cases j <;> simp [M0]
  have hopen (P : (Fin 1 → Digraph (Fin 3)) × (Fin 3 → Digraph (Fin 1)))
      (hP : P ∈ boundaryAdmissibleRanks θ) (j : Fin 3) (hj : j ≠ 0) :
      IsOpenTripletFor θ P.1 P.2 (.user 0 0 j) := by
    obtain ⟨M, hM⟩ :=
      ((isAdmissiblePartialRank_iff).mp ((mem_admissiblePartialRanks_iff).mp hP.1)).2.2
    obtain rfl : M = M0 := by
      have ht := θ.stableMatchings_eq ▸
        superStableMatchings_subset_stableMatchings_of_mem_admissible hP.1 hM
      rwa [hθ_st, Set.mem_singleton_iff] at ht
    refine (isOpenTripletFor_user_iff).mpr ⟨?_, Or.inr fun h ↦ by
      rw [hlock, Set.mem_singleton_iff] at h; exact hj (Prod.mk.inj h).2⟩
    by_contra hnot; refine isSuperStableMatching_iff.mp (mem_superStableMatchings_iff.mp hM) 0 j
      (isWeakBlockingPair_iff.mpr ⟨userWeaklyPrefers_iff.mpr ⟨by simp [M0, hj.symm],
        fun j₀ hj₀ ↦ (Option.some.inj (by simpa [M0] using hj₀) : 0 = j₀) ▸ hnot⟩,
       armWeaklyPrefers_iff.mpr ⟨fun hs ↦ by
          have h0 : M0 0 = some j := M0.eq_some_iff.mp hs; simp [M0] at h0; exact hj h0.symm,
        fun i₀ hi₀ ↦ by obtain rfl : i₀ = 0 := Subsingleton.elim _ _
                        have h0 : M0 0 = some j := M0.eq_some_iff.mp hi₀; simp [M0] at h0
                        exact absurd h0.symm hj⟩⟩)
  let C₁ : Finset (OpenTriplet 1 3) := {.user 0 0 1}
  let C₂ : Finset (OpenTriplet 1 3) := {.user 0 0 2}
  have hne : C₁ ≠ C₂ := by decide
  have hsupp1 : coverSupport θ C₁ = {(0, 1)} := by
    ext ⟨i, j⟩; rw [mem_coverSupport_iff, hlock]; fin_cases i; fin_cases j <;> simp [C₁]
  have hsupp2 : coverSupport θ C₂ = {(0, 2)} := by
    ext ⟨i, j⟩; rw [mem_coverSupport_iff, hlock]; fin_cases i; fin_cases j <;> simp [C₂]
  let lam₁ : BanditParams 1 3 :=
    { μ := fun _ ↦ vec3 p45 p910 p15, γ := fun _ _ ↦ p12
      noTies := (hasNoTies_iff).mpr ⟨fun _ ↦ vec3_inj (by norm_num [p45, p910])
        (by norm_num [p45, p15]) (by norm_num [p910, p15]), fun _ a b _ ↦ Subsingleton.elim a b⟩ }
  let lam₂ : BanditParams 1 3 :=
    { μ := fun _ ↦ vec3 p45 p12 p910, γ := fun _ _ ↦ p12
      noTies := (hasNoTies_iff).mpr ⟨fun _ ↦ vec3_inj (by norm_num [p45, p12])
        (by norm_num [p45, p910]) (by norm_num [p12, p910]), fun _ a b _ ↦ Subsingleton.elim a b⟩ }
  have hmin_sing (C : Finset (OpenTriplet 1 3)) (o : OpenTriplet 1 3) (hCeq : C = {o})
      (hcov : ∀ P ∈ boundaryAdmissibleRanks θ, IsOpenTripletFor θ P.1 P.2 o)
      (hre : (coverRealizeSet θ C).Nonempty) : IsMinimalCover θ C := by
    refine ⟨fun P hP ↦ ⟨o, hCeq ▸ Finset.mem_singleton_self o, hcov P hP⟩, fun C' hC' hcov' ↦ ?_,
      hre⟩
    rcases Finset.subset_singleton_iff.mp (hCeq ▸ hC'.1) with rfl | hEq
    · obtain ⟨P₀, hP₀⟩ := nonempty_boundaryAdmissibleRanks θ
      obtain ⟨_, ho', _⟩ := hcov' P₀ hP₀; simp at ho'
    · exact hC'.ne (hEq.trans hCeq.symm)
  have hC₁ : IsMinimalCover θ C₁ := hmin_sing C₁ (.user 0 0 1) rfl
    (fun P hP ↦ hopen P hP 1 (by decide))
    ⟨lam₁, (BanditParams.isInterior_iff lam₁).mpr (fun i j ↦ by
        fin_cases i; fin_cases j <;> norm_num [lam₁, vec3, p45, p910, p15, p12]),
      fun ⟨i, j⟩ hp ↦ by
        rw [hlock, Set.mem_singleton_iff] at hp; obtain ⟨rfl, rfl⟩ :=
          Prod.mk.inj hp; exact ⟨rfl, rfl⟩,
      fun o ho ↦ by rw [Finset.mem_singleton.mp ho, reversesTriplet_user_iff]
                    norm_num [lam₁, vec3, p45, p910],
      fun i j hij ↦ by rw [hsupp1, Set.mem_singleton_iff] at hij
                       fin_cases i; fin_cases j <;> simp_all [lam₁, θ, vec3]⟩
  have hC₂ : IsMinimalCover θ C₂ := hmin_sing C₂ (.user 0 0 2) rfl
    (fun P hP ↦ hopen P hP 2 (by decide))
    ⟨lam₂, (BanditParams.isInterior_iff lam₂).mpr (fun i j ↦ by
        fin_cases i; fin_cases j <;> norm_num [lam₂, vec3, p45, p12, p910]),
      fun ⟨i, j⟩ hp ↦ by
        rw [hlock, Set.mem_singleton_iff] at hp; obtain ⟨rfl, rfl⟩ :=
          Prod.mk.inj hp; exact ⟨rfl, rfl⟩,
      fun o ho ↦ by rw [Finset.mem_singleton.mp ho, reversesTriplet_user_iff]
                    norm_num [lam₂, vec3, p45, p910],
      fun i j hij ↦ by rw [hsupp2, Set.mem_singleton_iff] at hij
                       fin_cases i; fin_cases j <;> simp_all [lam₂, θ, vec3]⟩
  have hG : IsMatchingDisjointCoverGroup θ {C₁, C₂} :=
    isMatchingDisjointCoverGroup_iff_pairwise.mpr ⟨fun C hC ↦ by
      rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hC₁
      · exact (Finset.mem_singleton.mp hC') ▸ hC₂,
      fun D₁ hD₁ D₂ hD₂ hDne ↦ by
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁' <;>
          rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
        · exact absurd rfl hDne
        · rw [Finset.mem_singleton.mp hD₂', hsupp1, hsupp2]
          exact ⟨by simp, fun e₁ he₁ e₂ he₂ ↦ Or.inl (by simp_all)⟩
        · rw [Finset.mem_singleton.mp hD₁', hsupp1, hsupp2]
          exact ⟨by simp, fun e₁ he₁ e₂ he₂ ↦ Or.inl (by simp_all)⟩
        · exact absurd ((Finset.mem_singleton.mp hD₁').trans
            (Finset.mem_singleton.mp hD₂').symm) hDne⟩
  have hkl1 : 0 < coverKL θ C₁ := coverKL_pos_of_isMinimalCover hθ_int hC₁
  have hkl2 : 0 < coverKL θ C₂ := coverKL_pos_of_isMinimalCover hθ_int hC₂
  have hsum_le : (coverKL θ C₁)⁻¹ + (coverKL θ C₂)⁻¹ ≤ primalLowerVal θ := by
    have hfin := thm_centralized_lower_final hθ_int hG
    rwa [Finset.sum_pair hne] at hfin
  exact ⟨θ, C₁, C₂, rfl, rfl, hne, hθ_int, hC₁, hC₂, hG, hkl1, hkl2,
    add_pos (inv_pos.mpr hkl1) (inv_pos.mpr hkl2), hsum_le⟩

/-- Non-vacuity witness for `corr_wide_sub_log` (`lower.tex:84`): on `Fin 2 × Fin 2`, the interior
cyclic instance `U₀: 0 > 1, U₁: 1 > 0, A₀: 1 > 0, A₁: 0 > 1` has both `id` and `swap 0 1` as
stable matchings, so every pair is locked, every `P ∈ B(θ)` has no `θ`-open triplet, and
`corr_wide_sub_log` yields `primalLowerVal θ = 0` and a uniformly good `O_θ(1)`-regret policy. -/
theorem exists_wide_sub_log_fin2_2 :
    ∃ θ : BanditParams 2 2, θ.isInterior ∧
      (∃ P ∈ boundaryAdmissibleRanks θ, ∀ o, ¬ IsOpenTripletFor θ P.1 P.2 o) ∧
      badParamsEq5 θ = ∅ ∧ badParams θ = ∅ ∧ primalLowerVal θ = 0 ∧
      ∃ π : Policy 2 2, IsUniformlyGood π ∧
        (fun T : ℕ ↦ expectedBinaryRegretPolicy π θ T) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  let mat22 (a b c d : unitInterval) (i j : Fin 2) : unitInterval :=
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
  have mat22_inj {a b c d : unitInterval} (h0 : (a : ℝ) ≠ b) (h1 : (c : ℝ) ≠ d)
      (k : Fin 2) : Function.Injective (fun x ↦ (mat22 a b c d k x : ℝ)) := fun x y hxy ↦ by
    by_contra hne; fin_cases k <;> fin_cases x <;> fin_cases y <;> simp only [mat22] at hxy <;>
      first | exact absurd rfl hne | exact absurd hxy h0 | exact absurd hxy.symm h0 |
        exact absurd hxy h1 | exact absurd hxy.symm h1
  let θ : BanditParams 2 2 := ⟨mat22 p45 p15 p15 p45, mat22 p15 p45 p45 p15, (hasNoTies_iff).mpr
    ⟨mat22_inj (by norm_num [p45, p15]) (by norm_num [p15, p45]),
     mat22_inj (by norm_num [p15, p45]) (by norm_num [p45, p15])⟩⟩
  have hθ_int : θ.isInterior := (BanditParams.isInterior_iff θ).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [θ, mat22, p45, p15]
  let M_id : Fin 2 ≃. Fin 2 := (Equiv.refl (Fin 2)).toPEquiv
  let M_sw : Fin 2 ≃. Fin 2 := (Equiv.swap (0 : Fin 2) 1).toPEquiv
  have hM_sw0 : M_sw.symm 0 = some 1 := M_sw.eq_some_iff.mpr (by simp [M_sw])
  have hM_sw1 : M_sw.symm 1 = some 0 := M_sw.eq_some_iff.mpr (by simp [M_sw])
  have hM_id : M_id ∈ θ.stableMatchings := by
    simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
      userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.userRank_lt_iff]
    intro i j ⟨hu, _⟩; fin_cases i <;> fin_cases j
    · exact lt_irrefl _ (hu 0 (by simp [M_id]))
    · have := hu 0 (by simp [M_id]); norm_num [θ, mat22, p45, p15] at this
    · have := hu 1 (by simp [M_id]); norm_num [θ, mat22, p45, p15] at this
    · exact lt_irrefl _ (hu 1 (by simp [M_id]))
  have hM_sw : M_sw ∈ θ.stableMatchings := by
    simp only [BanditParams.mem_stableMatchings_iff, isStableMatching_iff, isBlockingPair_iff,
      userStrictlyPrefers_iff, armStrictlyPrefers_iff, BanditParams.armRank_lt_iff]
    intro i j ⟨_, ha⟩; fin_cases i <;> fin_cases j
    · have := ha 1 hM_sw0; norm_num [θ, mat22, p15, p45] at this
    · exact lt_irrefl _ (ha 0 hM_sw1)
    · exact lt_irrefl _ (ha 1 hM_sw0)
    · have := ha 0 hM_sw1; norm_num [θ, mat22, p15, p45] at this
  have hlock_all : ∀ p : Fin 2 × Fin 2, p ∈ lockedPairs θ := fun ⟨i, j⟩ ↦ by
    rw [mem_lockedPairs_iff]; fin_cases i <;> fin_cases j
    · exact ⟨M_id, hM_id, by simp [M_id]⟩
    · exact ⟨M_sw, hM_sw, by simp [M_sw]⟩
    · exact ⟨M_sw, hM_sw, by simp [M_sw]⟩
    · exact ⟨M_id, hM_id, by simp [M_id]⟩
  obtain ⟨P, hP⟩ := nonempty_boundaryAdmissibleRanks θ
  have hnoP : ∃ P ∈ boundaryAdmissibleRanks θ, ∀ o, ¬ IsOpenTripletFor θ P.1 P.2 o :=
    ⟨P, hP, fun o ho ↦ by cases o with
      | user i j j' =>
        rcases ((isOpenTripletFor_user_iff).mp ho).2 with h | h
        · exact h (hlock_all (i, j))
        · exact h (hlock_all (i, j'))
      | arm j i i' =>
        rcases ((isOpenTripletFor_arm_iff).mp ho).2 with h | h
        · exact h (hlock_all (i, j))
        · exact h (hlock_all (i', j))⟩
  exact ⟨θ, hθ_int, hnoP, corr_wide_sub_log (le_refl 2) θ hθ_int hnoP⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_15926
