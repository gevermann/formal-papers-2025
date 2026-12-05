module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Thomas Madden, Yang Zheng,
   "An accelerated proximal bundle method for convex optimization", arXiv:2512.04523 (v2),
   https://arxiv.org/abs/2512.04523. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04523.BundleTermination

/-!
# Double-Loop and Single-Loop Proximal Bundle Equivalence

Formalization of Appendix A.5 (`subsec:reinterpretation`) and constructive existence /
non-vacuity witnesses for double-loop (`alg:bundle`) and classical single-loop (`alg:PBM-classical`)
proximal bundle methods from Feng-Yi Liao, Thomas Madden, and Yang Zheng, *An accelerated proximal
bundle method for convex optimization* (`arXiv:2512.04523v2`).

## Main declarations

* `Papers.«arxiv-2512.04523».doubleLoopPBM_to_singleLoopPBM`,
  `Papers.«arxiv-2512.04523».singleLoopPBM_to_doubleLoopPBM`:
  exact bidirectional correspondence between double-loop (`alg:bundle`) and classical single-loop
  (`alg:PBM-classical`) proximal bundle trajectories (`subsec:reinterpretation`), including
  cycle-interior center constancy across all null steps.
* `Papers.«arxiv-2512.04523».exists_doubleLoopPBMSeq_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».exists_singleLoopPBMSeq_of_hasLipschitzGrad`,
  `Papers.«arxiv-2512.04523».exists_doubleLoopPBMSeq_nondegenerate`,
  `Papers.«arxiv-2512.04523».exists_singleLoopPBMSeq_nondegenerate`:
  constructive existence and standing-hypothesis non-vacuity witnesses.

## Source correspondence

Read against `main.tex` (`arXiv:2512.04523v2`):

* `\label{alg:bundle}`, `\label{alg:PBM-classical}`, `\label{eq:test}`,
  `\label{assumption:approximation-conditions}`, `\label{subsec:reinterpretation}`:
  `doubleLoopPBM_to_singleLoopPBM`, `singleLoopPBM_to_doubleLoopPBM`.
* Standing-hypothesis existence & non-vacuity witnesses:
  `exists_doubleLoopPBMSeq_of_hasLipschitzGrad`, `exists_singleLoopPBMSeq_of_hasLipschitzGrad`,
  `exists_doubleLoopPBMSeq_nondegenerate`, `exists_singleLoopPBMSeq_nondegenerate`.
-/

public section

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2512_04523

section SingleDoubleLoopEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pbmCycleStart_strictMono (numNullSteps : ℕ → ℕ) :
    StrictMono (pbmCycleStart numNullSteps) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    simp only [pbmCycleStart_succ]
    omega

private lemma exists_pbmCycle_interval (numNullSteps : ℕ → ℕ) (t : ℕ) :
    ∃ k : ℕ, pbmCycleStart numNullSteps k ≤ t ∧ t < pbmCycleStart numNullSteps (k + 1) := by
  induction t with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simp only [pbmCycleStart_zero, pbmCycleStart_succ]
    omega
  | succ t ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases hlt : t + 1 < pbmCycleStart numNullSteps (k + 1)
    · exact ⟨k, Nat.le_succ_of_le hlo, hlt⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [pbmCycleStart_succ (numNullSteps := numNullSteps) (k := k + 1)]
      omega

private lemma pbmCycle_interval_unique {numNullSteps : ℕ → ℕ} {k₁ k₂ t : ℕ}
    (h₁ : pbmCycleStart numNullSteps k₁ ≤ t ∧ t < pbmCycleStart numNullSteps (k₁ + 1))
    (h₂ : pbmCycleStart numNullSteps k₂ ≤ t ∧ t < pbmCycleStart numNullSteps (k₂ + 1)) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : pbmCycleStart numNullSteps (k₁ + 1) ≤ pbmCycleStart numNullSteps k₂ :=
      (pbmCycleStart_strictMono numNullSteps).monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : pbmCycleStart numNullSteps (k₂ + 1) ≤ pbmCycleStart numNullSteps k₁ :=
      (pbmCycleStart_strictMono numNullSteps).monotone (Nat.succ_le_of_lt hgt)
    omega

/-- Equivalence from double-loop PBM (`alg:bundle`) to classical single-loop PBM
(`alg:PBM-classical`, Appendix A.5 `subsec:reinterpretation`): flattening the inner loops of
`IsDoubleLoopPBMSeq` produces a single-loop PBM trajectory `(ySingle, zSingle, fSingle)` whose
center iterates remain constant equal to `y k` throughout cycle `k` (`∀ j ≤ numNullSteps k`) and
in particular at cycle boundaries `pbmCycleStart numNullSteps k`. -/
theorem doubleLoopPBM_to_singleLoopPBM {f : E → ℝ} {β ρ : ℝ}
    {y : ℕ → E} {numNullSteps : ℕ → ℕ}
    (hdouble : IsDoubleLoopPBMSeq f β ρ y numNullSteps) :
    ∃ (ySingle zSingle : ℕ → E) (fSingle : ℕ → E → ℝ),
      IsSingleLoopPBMSeq f β ρ ySingle zSingle fSingle ∧
      (∀ k : ℕ, ySingle (pbmCycleStart numNullSteps k) = y k) ∧
      (∀ k : ℕ, ∀ j ≤ numNullSteps k, ySingle (pbmCycleStart numNullSteps k + j) = y k) := by
  choose zWit fWit hbmWit hnullWit hdescWit hyNextWit using hdouble
  let cyc : ℕ → ℕ := fun t ↦ Classical.choose (exists_pbmCycle_interval numNullSteps t)
  have hcyc_spec : ∀ t : ℕ, pbmCycleStart numNullSteps (cyc t) ≤ t ∧
      t < pbmCycleStart numNullSteps (cyc t + 1) :=
    fun t ↦ Classical.choose_spec (exists_pbmCycle_interval numNullSteps t)
  have hcyc_eq : ∀ {k : ℕ} (t : ℕ), pbmCycleStart numNullSteps k ≤ t →
      t < pbmCycleStart numNullSteps (k + 1) → cyc t = k :=
    fun t hlo hhi ↦ pbmCycle_interval_unique (hcyc_spec t) ⟨hlo, hhi⟩
  let loc : ℕ → ℕ := fun t ↦ t - pbmCycleStart numNullSteps (cyc t)
  have hloc_le : ∀ t : ℕ, loc t ≤ numNullSteps (cyc t) := by
    intro t
    have h := hcyc_spec t
    simp only [loc, pbmCycleStart_succ] at h ⊢
    omega
  let ySingle : ℕ → E := fun t ↦ y (cyc t)
  let zSingle : ℕ → E := fun t ↦ zWit (cyc t) (loc t)
  let fSingle : ℕ → E → ℝ := fun t ↦ fWit (cyc t) (loc t)
  have hcyc0 : cyc 0 = 0 := by
    apply hcyc_eq 0 le_rfl
    simp only [pbmCycleStart_zero, pbmCycleStart_succ]
    omega
  have hloc0 : loc 0 = 0 := by
    simp only [loc, hcyc0, pbmCycleStart_zero, Nat.sub_zero]
  have hsucc_same : ∀ t : ℕ, loc t < numNullSteps (cyc t) →
      cyc (t + 1) = cyc t ∧ loc (t + 1) = loc t + 1 := by
    intro t hlt
    have h := hcyc_spec t
    have hc : cyc (t + 1) = cyc t := by
      apply hcyc_eq (t + 1) (Nat.le_succ_of_le h.1)
      simp only [loc, pbmCycleStart_succ] at h hlt ⊢
      omega
    refine ⟨hc, ?_⟩
    simp only [loc, hc] at h ⊢
    omega
  have hsucc_next : ∀ t : ℕ, loc t = numNullSteps (cyc t) →
      cyc (t + 1) = cyc t + 1 ∧ loc (t + 1) = 0 := by
    intro t heq
    have h := hcyc_spec t
    have ht1 : t + 1 = pbmCycleStart numNullSteps (cyc t + 1) := by
      simp only [loc, pbmCycleStart_succ] at h heq ⊢
      omega
    have hc : cyc (t + 1) = cyc t + 1 := by
      apply hcyc_eq (t + 1) (by omega)
      rw [ht1]
      simp only [pbmCycleStart_succ]
      omega
    refine ⟨hc, ?_⟩
    simp only [loc, hc]
    rw [ht1, Nat.sub_self]
  have hy_const : ∀ k : ℕ, ∀ j ≤ numNullSteps k,
      ySingle (pbmCycleStart numNullSteps k + j) = y k := by
    intro k j hj
    have hc : cyc (pbmCycleStart numNullSteps k + j) = k := by
      apply hcyc_eq (pbmCycleStart numNullSteps k + j) (Nat.le_add_right _ _)
      simp only [pbmCycleStart_succ]
      omega
    simp only [ySingle, hc]
  refine ⟨ySingle, zSingle, fSingle, ?_, fun k ↦ by simpa using hy_const k 0 (Nat.zero_le _),
    hy_const⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [zSingle, ySingle, hcyc0, hloc0]
    exact (hbmWit 0).init_eq
  · intro t
    exact (hbmWit (cyc t)).model_convex (loc t)
  · intro t
    rcases lt_or_eq_of_le (hloc_le t) with hlt | heq
    · obtain ⟨hc, hl⟩ := hsucc_same t hlt
      simp only [zSingle, ySingle, fSingle, hc, hl]
      exact (hbmWit (cyc t)).trial_min (loc t)
    · obtain ⟨hc, hl⟩ := hsucc_next t heq
      have hz_eq : zSingle (t + 1) = zWit (cyc t) (loc t + 1) := by
        simp only [zSingle, hc, hl]
        rw [(hbmWit (cyc t + 1)).init_eq, hyNextWit (cyc t), heq]
      simp only [ySingle, fSingle, hz_eq]
      exact (hbmWit (cyc t)).trial_min (loc t)
  · intro t w
    exact (hbmWit (cyc t)).lower_approx (loc t) w
  · intro t
    exact (hbmWit (cyc t)).subgrad_lower (loc t)
  · intro t hdesc
    rcases lt_or_eq_of_le (hloc_le t) with hlt | heq
    · obtain ⟨hc, hl⟩ := hsucc_same t hlt
      simp only [ySingle, fSingle, zSingle, hc, hl] at hdesc
      exact absurd hdesc (hnullWit (cyc t) (loc t) hlt)
    · obtain ⟨hc, hl⟩ := hsucc_next t heq
      simp only [ySingle, zSingle, hc, hl]
      rw [(hbmWit (cyc t + 1)).init_eq, hyNextWit (cyc t)]
  · intro t hnull
    rcases lt_or_eq_of_le (hloc_le t) with hlt | heq
    · obtain ⟨hc, hl⟩ := hsucc_same t hlt
      refine ⟨?_, ?_⟩
      · simp only [ySingle, hc]
      · intro w
        simp only [ySingle, zSingle, fSingle, hc, hl]
        exact (hbmWit (cyc t)).agg_lower (loc t) w
    · obtain ⟨hc, hl⟩ := hsucc_next t heq
      have hz_eq : zSingle (t + 1) = zWit (cyc t) (loc t + 1) := by
        simp only [zSingle, hc, hl]
        rw [(hbmWit (cyc t + 1)).init_eq, hyNextWit (cyc t), heq]
      have hdesc : SatisfiesDescentTest f (fSingle t) β (ySingle t) (zSingle (t + 1)) := by
        simp only [ySingle, fSingle, hz_eq]
        rw [heq]
        exact hdescWit (cyc t)
      exact absurd hdesc hnull

private lemma singleLoop_cycle_step {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {ySingle zSingle : ℕ → E} {fSingle : ℕ → E → ℝ}
    (hsingle : IsSingleLoopPBMSeq f β ρ ySingle zSingle fSingle)
    (t₀ : ℕ) (hz0 : zSingle t₀ = ySingle t₀) :
    ∃ n : ℕ,
      IsProxDescentOutput f β ρ (ySingle t₀) (ySingle (t₀ + (n + 1))) n ∧
      (∀ j ≤ n, ySingle (t₀ + j) = ySingle t₀) ∧
      SatisfiesDescentTest f (fSingle (t₀ + n)) β (ySingle t₀)
        (ySingle (t₀ + (n + 1))) ∧
      zSingle (t₀ + (n + 1)) = ySingle (t₀ + (n + 1)) := by
  classical
  have hex : ∃ n : ℕ,
      SatisfiesDescentTest f (fSingle (t₀ + n)) β (ySingle t₀) (zSingle (t₀ + n + 1)) := by
    by_contra hall
    push Not at hall
    have hy_const : ∀ j : ℕ, ySingle (t₀ + j) = ySingle t₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hnull_j : ¬ SatisfiesDescentTest f (fSingle (t₀ + j)) β
            (ySingle (t₀ + j)) (zSingle (t₀ + j + 1)) := by
          rw [ih]
          exact hall j
        exact (hsingle.null_update (t₀ + j) hnull_j).1.trans ih
    have hbm_inf : IsBundleModelSeq f ρ (ySingle t₀)
        (fun j ↦ zSingle (t₀ + j)) (fun j ↦ fSingle (t₀ + j)) := by
      refine ⟨by simpa using hz0, fun j ↦ hsingle.model_convex (t₀ + j),
        fun j ↦ ?_, fun j y ↦ hsingle.lower_approx (t₀ + j) y,
        fun j ↦ hsingle.subgrad_lower (t₀ + j), fun j y ↦ ?_⟩
      · have hmin := hsingle.trial_min (t₀ + j)
        rwa [hy_const j] at hmin
      · have hnull_j : ¬ SatisfiesDescentTest f (fSingle (t₀ + j)) β
            (ySingle (t₀ + j)) (zSingle (t₀ + j + 1)) := by
          rw [hy_const j]
          exact hall j
        have hagg := (hsingle.null_update (t₀ + j) hnull_j).2 y
        rwa [hy_const j] at hagg
    set C := 16 * (M + ρ) ^ 3 / ((1 - β) ^ 2 * ρ ^ 3)
    have hb := bundle_null_steps_add_one_le hconv hsmooth hβ0 hβ1 hρ hbm_inf (⌈C⌉₊ + 1)
      (fun j _ ↦ hall j)
    have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
    push_cast at hb
    linarith
  let n := Nat.find hex
  have hnull_lt : ∀ j < n,
      ¬ SatisfiesDescentTest f (fSingle (t₀ + j)) β (ySingle t₀) (zSingle (t₀ + j + 1)) :=
    fun j hj ↦ Nat.find_min hex hj
  have hdesc_n :
      SatisfiesDescentTest f (fSingle (t₀ + n)) β (ySingle t₀) (zSingle (t₀ + n + 1)) :=
    Nat.find_spec hex
  have hy_le : ∀ j ≤ n, ySingle (t₀ + j) = ySingle t₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hj_lt : j < n := Nat.lt_of_succ_le hj
      have ih' := ih hj_lt.le
      have hnull_j : ¬ SatisfiesDescentTest f (fSingle (t₀ + j)) β
          (ySingle (t₀ + j)) (zSingle (t₀ + j + 1)) := by
        rw [ih']
        exact hnull_lt j hj_lt
      exact (hsingle.null_update (t₀ + j) hnull_j).1.trans ih'
  have hy_n : ySingle (t₀ + n) = ySingle t₀ := hy_le n le_rfl
  have hdesc_n' :
      SatisfiesDescentTest f (fSingle (t₀ + n)) β (ySingle (t₀ + n)) (zSingle (t₀ + n + 1)) := by
    rwa [hy_n]
  have hy_next : ySingle (t₀ + (n + 1)) = zSingle (t₀ + n + 1) := by
    rw [← Nat.add_assoc]
    exact hsingle.descent_update (t₀ + n) hdesc_n'
  have hz_next : zSingle (t₀ + (n + 1)) = ySingle (t₀ + (n + 1)) := by
    rw [hy_next, Nat.add_assoc]
  obtain ⟨zBM, fBM, hbm, hzBM_eq, hfBM_eq⟩ :=
    exists_isBundleModelSeq_extension hconv hsmooth hρ (ySingle t₀) n
      (fun j ↦ zSingle (t₀ + j)) (fun j ↦ fSingle (t₀ + j))
      (by simpa using hz0)
      (fun j _ ↦ hsingle.model_convex (t₀ + j))
      (fun j hj ↦ by
        have hmin := hsingle.trial_min (t₀ + j)
        rwa [hy_le j hj, Nat.add_assoc] at hmin)
      (fun j _ y ↦ hsingle.lower_approx (t₀ + j) y)
      (fun j _ ↦ hsingle.subgrad_lower (t₀ + j))
      (fun j hj y ↦ by
        have hnull_j : ¬ SatisfiesDescentTest f (fSingle (t₀ + j)) β
            (ySingle (t₀ + j)) (zSingle (t₀ + j + 1)) := by
          rw [hy_le j hj.le]
          exact hnull_lt j hj
        have hagg := (hsingle.null_update (t₀ + j) hnull_j).2 y
        rw [hy_le j hj.le, Nat.add_assoc] at hagg
        exact hagg)
  have hout : IsProxDescentOutput f β ρ (ySingle t₀) (ySingle (t₀ + (n + 1))) n := by
    refine ⟨zBM, fBM, hbm, fun j hj ↦ ?_, ?_, ?_⟩
    · rw [hfBM_eq j hj.le, hzBM_eq (j + 1) (by omega), ← Nat.add_assoc]
      exact hnull_lt j hj
    · rw [hfBM_eq n le_rfl, hzBM_eq (n + 1) le_rfl, ← Nat.add_assoc]
      exact hdesc_n
    · rw [hy_next, hzBM_eq (n + 1) le_rfl, Nat.add_assoc]
  refine ⟨n, hout, hy_le, ?_, hz_next⟩
  rwa [hy_next]

/-- Converse equivalence from classical single-loop PBM (`alg:PBM-classical`) to double-loop PBM
(`alg:bundle`, Appendix A.5 `subsec:reinterpretation`): for any convex `M`-smooth `f`, `0 < β < 1`,
and `0 < ρ`, every single-loop PBM trajectory `(ySingle, zSingle, fSingle)` partitions into finite
cycles `pbmCycleStart numNullSteps k` whose cycle-boundary iterates form an `IsDoubleLoopPBMSeq`
trajectory, with `ySingle` constant across all null steps within each cycle and taking a descent
step at `j = numNullSteps k`. -/
theorem singleLoopPBM_to_doubleLoopPBM {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ)
    {ySingle zSingle : ℕ → E} {fSingle : ℕ → E → ℝ}
    (hsingle : IsSingleLoopPBMSeq f β ρ ySingle zSingle fSingle) :
    ∃ numNullSteps : ℕ → ℕ,
      IsDoubleLoopPBMSeq f β ρ (fun k ↦ ySingle (pbmCycleStart numNullSteps k)) numNullSteps ∧
      (∀ k : ℕ, ∀ j ≤ numNullSteps k,
        ySingle (pbmCycleStart numNullSteps k + j) = ySingle (pbmCycleStart numNullSteps k)) ∧
      (∀ k : ℕ, SatisfiesDescentTest f
        (fSingle (pbmCycleStart numNullSteps k + numNullSteps k)) β
        (ySingle (pbmCycleStart numNullSteps k))
        (ySingle (pbmCycleStart numNullSteps (k + 1)))) := by
  classical
  let stepFn : {t : ℕ // zSingle t = ySingle t} → ℕ := fun t ↦
    Classical.choose (singleLoop_cycle_step hconv hsmooth hβ0 hβ1 hρ hsingle t.1 t.2)
  let hstepFn := fun (t : {t : ℕ // zSingle t = ySingle t}) ↦
    Classical.choose_spec (singleLoop_cycle_step hconv hsmooth hβ0 hβ1 hρ hsingle t.1 t.2)
  let cycRec : ℕ → {t : ℕ // zSingle t = ySingle t} :=
    Nat.rec ⟨0, hsingle.init_eq⟩ fun _ tk ↦
      ⟨tk.1 + (stepFn tk + 1), (hstepFn tk).2.2.2⟩
  let numNullSteps : ℕ → ℕ := fun k ↦ stepFn (cycRec k)
  have hstart : ∀ k : ℕ, (cycRec k).1 = pbmCycleStart numNullSteps k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (cycRec k).1 + (stepFn (cycRec k) + 1) = pbmCycleStart numNullSteps (k + 1)
      rw [ih, pbmCycleStart_succ]
  refine ⟨numNullSteps, fun k ↦ ?_, fun k j hj ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    rw [pbmCycleStart_succ, ← hstart k]
    exact (hstepFn (cycRec k)).1
  · have hspec := (hstepFn (cycRec k)).2.1 j hj
    rwa [hstart k] at hspec
  · rw [pbmCycleStart_succ, ← hstart k]
    exact (hstepFn (cycRec k)).2.2.1

end SingleDoubleLoopEquiv

section ExistenceAndNonVacuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constructive existence of a double-loop proximal bundle trajectory (`alg:bundle`) starting from
any `y₀ : E` for any convex `M`-smooth function `f` with gradient `g`, `0 < β < 1`, and `0 < ρ`. -/
theorem exists_doubleLoopPBMSeq_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (y₀ : E) :
    ∃ (y : ℕ → E) (numNullSteps : ℕ → ℕ),
      y 0 = y₀ ∧ IsDoubleLoopPBMSeq f β ρ y numNullSteps := by
  classical
  let step : E → E × ℕ := fun yₖ ↦
    let hex := exists_proxDescentOutput_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ yₖ
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  let y : ℕ → E := Nat.rec y₀ fun _ yk ↦ (step yk).1
  let numNullSteps : ℕ → ℕ := fun k ↦ (step (y k)).2
  refine ⟨y, numNullSteps, rfl, fun k ↦ ?_⟩
  exact Classical.choose_spec (Classical.choose_spec
    (exists_proxDescentOutput_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ (y k)))

/-- Constructive existence of a classical single-loop proximal bundle trajectory
(`alg:PBM-classical`) starting from any `y₀ : E` for any convex `M`-smooth function `f` with
gradient `g`, `0 < β < 1`, and `0 < ρ`. -/
theorem exists_singleLoopPBMSeq_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {M ρ β : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad M f g)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (y₀ : E) :
    ∃ (ySingle zSingle : ℕ → E) (fSingle : ℕ → E → ℝ),
      ySingle 0 = y₀ ∧ IsSingleLoopPBMSeq f β ρ ySingle zSingle fSingle := by
  obtain ⟨y, numNullSteps, hy0, hdouble⟩ :=
    exists_doubleLoopPBMSeq_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ y₀
  obtain ⟨ySingle, zSingle, fSingle, hsingle, hcyc, _⟩ := doubleLoopPBM_to_singleLoopPBM hdouble
  refine ⟨ySingle, zSingle, fSingle, ?_, hsingle⟩
  rw [← hy0, ← hcyc 0, pbmCycleStart_zero]

private lemma quadratic_convex_and_smooth {M : ℝ} (hM : 0 < M) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    let g : E → E := fun x ↦ M • x
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad M f g ∧ (0 : E) ∈ optSet f := by
  intro f g
  have hopt : (0 : E) ∈ optSet f := by
    rw [mem_optSet_iff]
    intro y
    simp only [f, norm_zero, sq, mul_zero]
    positivity
  exact ⟨convexOn_half_mul_norm_sq hM.le, hasLipschitzGrad_half_mul_norm_sq hM.le, hopt⟩

/-- Standing-hypothesis non-vacuity witness for the double-loop proximal bundle method
(`alg:bundle`): for any `M > 0`, `0 < β < 1`, `ρ > 0`, and initial center `y₀ : E`, on
`f x = (M / 2) * ‖x‖ ^ 2` with gradient `g x = M • x`, all standing hypotheses hold jointly
(`ConvexOn ℝ univ f`, `TauCeti.HasLipschitzGrad M f g`, `(0 : E) ∈ optSet f`) and there exists
a non-trivial `IsDoubleLoopPBMSeq` trajectory with `y 0 = y₀` (and `y 1 ≠ y 0` whenever
`y₀ ≠ 0`). -/
theorem exists_doubleLoopPBMSeq_nondegenerate {M ρ β : ℝ}
    (hM : 0 < M) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (y₀ : E) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    let g : E → E := fun x ↦ M • x
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f g ∧
    (0 : E) ∈ optSet f ∧
    ∃ (y : ℕ → E) (numNullSteps : ℕ → ℕ),
      y 0 = y₀ ∧ IsDoubleLoopPBMSeq f β ρ y numNullSteps ∧ (y₀ ≠ 0 → y 1 ≠ y 0) := by
  intro f g
  obtain ⟨hconv, hsmooth, hopt⟩ := quadratic_convex_and_smooth (E := E) hM
  obtain ⟨y, numNullSteps, hy0, hdouble⟩ :=
    exists_doubleLoopPBMSeq_of_hasLipschitzGrad hconv hsmooth hβ0 hβ1 hρ y₀
  refine ⟨hconv, hsmooth, hopt, y, numNullSteps, hy0, hdouble, fun hy₀_ne heq ↦ ?_⟩
  obtain ⟨z, fModel, hbm, _, hdesc, hy1⟩ := hdouble 0
  have hz_eq : z (numNullSteps 0 + 1) = y₀ := by rw [← hy1, heq, hy0]
  have hmin := hbm.trial_min (numNullSteps 0)
  rw [hy0, hz_eq] at hmin
  have hsub := (isProxSubproblemMinimizer_iff_mem_realSubdiff
    (hbm.model_convex (numNullSteps 0)) hρ).mp hmin
  rw [sub_self, smul_zero] at hsub
  have hlow0 : fModel (numNullSteps 0) y₀ ≤ fModel (numNullSteps 0) 0 := by
    have h1 := mem_realSubdiff_iff.mp hsub 0
    simp only [inner_zero_left, add_zero] at h1
    exact h1
  have hf0 : fModel (numNullSteps 0) 0 ≤ 0 := by
    have h1 := hbm.lower_approx (numNullSteps 0) 0
    simp only [norm_zero, sq, mul_zero] at h1
    exact h1
  rw [satisfiesDescentTest_iff, hy0, hz_eq, sub_self] at hdesc
  have hle0 : M / 2 * ‖y₀‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖y₀‖ = 0 := by
    have hsq : ‖y₀‖ ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact hy₀_ne (norm_eq_zero.mp hnorm0)

/-- Standing-hypothesis non-vacuity witness for the classical single-loop proximal bundle method
(`alg:PBM-classical`, `assumption:approximation-conditions`): for any `M > 0`, `0 < β < 1`,
`ρ > 0`, and initial center `y₀ : E`, on `f x = (M / 2) * ‖x‖ ^ 2` with gradient `g x = M • x`,
all standing hypotheses hold jointly and there exists a non-trivial `IsSingleLoopPBMSeq`
trajectory with `ySingle 0 = y₀` (and `∃ t, ySingle t ≠ y₀` whenever `y₀ ≠ 0`). -/
theorem exists_singleLoopPBMSeq_nondegenerate {M ρ β : ℝ}
    (hM : 0 < M) (hβ0 : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρ) (y₀ : E) :
    let f : E → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2
    let g : E → E := fun x ↦ M • x
    ConvexOn ℝ univ f ∧
    TauCeti.HasLipschitzGrad M f g ∧
    (0 : E) ∈ optSet f ∧
    ∃ (ySingle zSingle : ℕ → E) (fSingle : ℕ → E → ℝ),
      ySingle 0 = y₀ ∧
      IsSingleLoopPBMSeq f β ρ ySingle zSingle fSingle ∧
      (y₀ ≠ 0 → ∃ t : ℕ, ySingle t ≠ y₀) := by
  intro f g
  obtain ⟨hconv, hsmooth, hopt, y, numNullSteps, hy0, hdouble, hne⟩ :=
    exists_doubleLoopPBMSeq_nondegenerate (E := E) hM hβ0 hβ1 hρ y₀
  obtain ⟨ySingle, zSingle, fSingle, hsingle, hcyc, _⟩ := doubleLoopPBM_to_singleLoopPBM hdouble
  refine ⟨hconv, hsmooth, hopt, ySingle, zSingle, fSingle, ?_, hsingle, fun hy₀_ne ↦ ?_⟩
  · rw [← hy0, ← hcyc 0, pbmCycleStart_zero]
  · refine ⟨pbmCycleStart numNullSteps 1, ?_⟩
    rw [hcyc 1, ← hy0]
    exact hne hy₀_ne

end ExistenceAndNonVacuity

end Papers.arxiv_2512_04523
