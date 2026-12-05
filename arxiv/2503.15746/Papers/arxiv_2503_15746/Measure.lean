module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.DependentPercolation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2503_15746.Defs
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Polluted Modified Bootstrap Percolation: Product Measure, Augmented Dynamics, and Good Boxes

This module defines the vertical-pair augmented bootstrap dynamics (`mbpVertAugStep`,
`main.tex:514-518`), the infinite product probability measure $\mathbb{P}_{p,q}$ (`pollutedMeasure`,
`main.tex:192-194`), single-site and finite cylinder probability formulas, the origin eventual
occupation probability (`originOccProb`), and the Section 3 good-box partition and predicates
(`goodBox`, `IsGoodSquare`, `IsGoodBox`, `main.tex:540-557`).
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory Combinatorics.Grid

/-! ### Vertical-pair augmented dynamics (`main.tex:514-518`) -/

/-- One step of the augmented dynamics (`main.tex:516-518`) in which an open site also becomes
occupied when both its North and South neighbors are occupied. -/
def mbpVertAugStep (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : SiteState :=
  match ξ x with
  | .closed => .closed
  | .occupied => .occupied
  | .openSite =>
      if (hasHorizOccupied ξ x ∧ hasVertOccupied ξ x) ∨ hasBothVertOccupied ξ x
      then .occupied else .openSite

/-- $n$-step iterate of `mbpVertAugStep`. -/
def mbpVertAugIter (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) : (ℤ × ℤ) → SiteState :=
  mbpVertAugStep^[n] ξ

/-- Eventual occupation under the vertical-pair augmented dynamics (`main.tex:516-518`). -/
def EventuallyVertAugOccupied (ξ : (ℤ × ℤ) → SiteState) (x : ℤ × ℤ) : Prop :=
  ∃ n : ℕ, mbpVertAugIter n ξ x = .occupied

lemma mbpVertAugIter_def (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugIter n ξ = mbpVertAugStep^[n] ξ := by rfl

lemma eventuallyVertAugOccupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    EventuallyVertAugOccupied ξ x ↔ ∃ n : ℕ, mbpVertAugIter n ξ x = .occupied := by rfl

@[simp] lemma mbpVertAugIter_zero (ξ : (ℤ × ℤ) → SiteState) : mbpVertAugIter 0 ξ = ξ := by rfl

@[simp] lemma mbpVertAugIter_succ (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpVertAugIter (n + 1) ξ = mbpVertAugStep (mbpVertAugIter n ξ) := by
  simp [mbpVertAugIter, Function.iterate_succ_apply']

@[simp] lemma mbpVertAugStep_eq_closed_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugStep ξ x = .closed ↔ ξ x = .closed := by
  unfold mbpVertAugStep
  rcases ξ x with _ | _ | _ <;> split_ifs <;> simp

@[simp] lemma mbpVertAugIter_eq_closed_iff {n : ℕ} {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugIter n ξ x = .closed ↔ ξ x = .closed := by
  induction n with
  | zero => simp
  | succ n ih => rw [mbpVertAugIter_succ, mbpVertAugStep_eq_closed_iff, ih]

lemma mbpVertAugStep_eq_occupied_iff {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ} :
    mbpVertAugStep ξ x = .occupied ↔
      ξ x = .occupied ∨ (ξ x ≠ .closed ∧
        ((hasHorizOccupied ξ x ∧ hasVertOccupied ξ x) ∨ hasBothVertOccupied ξ x)) := by
  rcases h : ξ x with _ | _ | _
  · simp [mbpVertAugStep, h]
  · simp only [mbpVertAugStep, h]
    split_ifs with g
    · exact iff_of_true rfl (Or.inr ⟨by decide, g⟩)
    · exact iff_of_false (by decide) fun H ↦ H.elim (by decide) fun ⟨_, hg⟩ ↦ g hg
  · simp [mbpVertAugStep, h]

lemma mbpStep_le_mbpVertAugStep (ξ : (ℤ × ℤ) → SiteState) : mbpStep ξ ≤ mbpVertAugStep ξ := by
  intro x
  rw [mbpStep_def]
  unfold mbpVertAugStep
  rcases ξ x with _ | _ | _
  · exact le_rfl
  · split_ifs with g1 g2 g2
    · exact le_rfl
    · exact absurd (Or.inl g1) g2
    · exact SiteState.openSite_le_occupied
    · exact le_rfl
  · exact le_rfl

lemma mbpVertAugStep_mono : Monotone mbpVertAugStep := by
  intro ξ₁ ξ₂ hle x
  have hx : ξ₁ x ≤ ξ₂ x := hle x
  have hH : hasHorizOccupied ξ₁ x → hasHorizOccupied ξ₂ x := by
    rw [hasHorizOccupied_iff, hasHorizOccupied_iff]
    rintro (hl | hr)
    · left; exact SiteState.occupied_le_iff.mp (hl ▸ hle _)
    · right; exact SiteState.occupied_le_iff.mp (hr ▸ hle _)
  have hV : hasVertOccupied ξ₁ x → hasVertOccupied ξ₂ x := by
    rw [hasVertOccupied_iff, hasVertOccupied_iff]
    rintro (hd | hu)
    · left; exact SiteState.occupied_le_iff.mp (hd ▸ hle _)
    · right; exact SiteState.occupied_le_iff.mp (hu ▸ hle _)
  have hBV : hasBothVertOccupied ξ₁ x → hasBothVertOccupied ξ₂ x := by
    rw [hasBothVertOccupied_iff, hasBothVertOccupied_iff]
    exact fun ⟨hd, hu⟩ ↦
      ⟨SiteState.occupied_le_iff.mp (hd ▸ hle _), SiteState.occupied_le_iff.mp (hu ▸ hle _)⟩
  rcases h1 : ξ₁ x with _ | _ | _
  · simp only [mbpVertAugStep, h1]; exact SiteState.closed_le _
  · rcases h2 : ξ₂ x with _ | _ | _
    · exfalso; rw [h1, h2, SiteState.le_iff_toNat_le] at hx; simp at hx
    · simp only [mbpVertAugStep, h1, h2]
      split_ifs with g1 g2 g2
      · exact le_rfl
      · rcases g1 with ⟨hh, hv⟩ | hbv
        · exact absurd (Or.inl ⟨hH hh, hV hv⟩) g2
        · exact absurd (Or.inr (hBV hbv)) g2
      · exact SiteState.openSite_le_occupied
      · exact le_rfl
    · simp only [mbpVertAugStep, h2]; exact SiteState.le_occupied _
  · have h2 : ξ₂ x = .occupied := SiteState.occupied_le_iff.mp (h1 ▸ hx)
    simp only [mbpVertAugStep, h1, h2]; exact le_rfl

lemma mbpIter_le_mbpVertAugIter (n : ℕ) (ξ : (ℤ × ℤ) → SiteState) :
    mbpIter n ξ ≤ mbpVertAugIter n ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mbpIter_succ, mbpVertAugIter_succ]
    exact (mbpStep_le_mbpVertAugStep _).trans (mbpVertAugStep_mono ih)

lemma EventuallyOccupied.to_vertAug {ξ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : EventuallyOccupied ξ x) : EventuallyVertAugOccupied ξ x := by
  rw [eventuallyOccupied_iff] at h
  rcases h with ⟨n, hn⟩
  exact ⟨n, SiteState.occupied_le_iff.mp (hn ▸ mbpIter_le_mbpVertAugIter n ξ x)⟩

lemma eventuallyVertAugOccupied_subset_of_closed {ξ : (ℤ × ℤ) → SiteState} {S : Set (ℤ × ℤ)}
    (hinit : ∀ x, ξ x = .occupied → x ∈ S)
    (hstep : ∀ x, ξ x ≠ .closed →
      (((x.1 - 1, x.2) ∈ S ∨ (x.1 + 1, x.2) ∈ S) ∧
        ((x.1, x.2 - 1) ∈ S ∨ (x.1, x.2 + 1) ∈ S) ∨
        ((x.1, x.2 - 1) ∈ S ∧ (x.1, x.2 + 1) ∈ S)) → x ∈ S) :
    {x | EventuallyVertAugOccupied ξ x} ⊆ S := by
  have hiter : ∀ n x, mbpVertAugIter n ξ x = .occupied → x ∈ S := by
    intro n
    induction n with
    | zero => intro x hx; exact hinit x (by simpa using hx)
    | succ n ih =>
      intro x hx
      rw [mbpVertAugIter_succ, mbpVertAugStep_eq_occupied_iff] at hx
      rcases hx with hx | ⟨hc, hcond⟩
      · exact ih x hx
      · refine hstep x (fun h ↦ hc (mbpVertAugIter_eq_closed_iff.mpr h)) ?_
        rcases hcond with ⟨hH, hV⟩ | hBV
        · rw [hasHorizOccupied_iff] at hH; rw [hasVertOccupied_iff] at hV
          left
          exact ⟨hH.elim (fun h ↦ Or.inl (ih _ h)) (fun h ↦ Or.inr (ih _ h)),
            hV.elim (fun h ↦ Or.inl (ih _ h)) (fun h ↦ Or.inr (ih _ h))⟩
        · rw [hasBothVertOccupied_iff] at hBV
          right; exact ⟨ih _ hBV.1, ih _ hBV.2⟩
  rintro x ⟨n, hn⟩
  exact hiter n x hn

lemma mbpVertAugIter_congr_l1Ball {n : ℕ} {ξ₁ ξ₂ : (ℤ × ℤ) → SiteState} {x : ℤ × ℤ}
    (h : ∀ y, l1DistZ2 y x ≤ n → ξ₁ y = ξ₂ y) :
    mbpVertAugIter n ξ₁ x = mbpVertAugIter n ξ₂ x := by
  induction n generalizing x with
  | zero => simp [h x (by simp)]
  | succ n ih =>
    have hstep (w : ℤ × ℤ) (hw : l1DistZ2 w x ≤ 1) :
        mbpVertAugIter n ξ₁ w = mbpVertAugIter n ξ₂ w :=
      ih fun y hy ↦ h y ((l1DistZ2_triangle y w x).trans (by omega))
    have hx := hstep x (by simp)
    have hW := hstep (x.1 - 1, x.2) (by simp [l1DistZ2_def])
    have hE := hstep (x.1 + 1, x.2) (by simp [l1DistZ2_def])
    have hS := hstep (x.1, x.2 - 1) (by simp [l1DistZ2_def])
    have hN := hstep (x.1, x.2 + 1) (by simp [l1DistZ2_def])
    have hH : hasHorizOccupied (mbpVertAugIter n ξ₁) x ↔
        hasHorizOccupied (mbpVertAugIter n ξ₂) x := by simp [hW, hE]
    have hV : hasVertOccupied (mbpVertAugIter n ξ₁) x ↔
        hasVertOccupied (mbpVertAugIter n ξ₂) x := by simp [hS, hN]
    have hBV : hasBothVertOccupied (mbpVertAugIter n ξ₁) x ↔
        hasBothVertOccupied (mbpVertAugIter n ξ₂) x := by simp [hS, hN]
    rw [mbpVertAugIter_succ, mbpVertAugIter_succ]
    unfold mbpVertAugStep
    rw [hx]
    rcases mbpVertAugIter n ξ₂ x with _ | _ | _
    · rfl
    · simp only [hH, hV, hBV]
    · rfl

lemma measurable_mbpVertAugIter (n : ℕ) (x : ℤ × ℤ) :
    Measurable fun ξ : (ℤ × ℤ) → SiteState ↦ mbpVertAugIter n ξ x := by
  classical
  let B := l1BallFinset x n
  let res : ((ℤ × ℤ) → SiteState) → (B → SiteState) := fun ξ y ↦ ξ y.1
  let extCfg : (B → SiteState) → ((ℤ × ℤ) → SiteState) :=
    fun σ y ↦ if hy : y ∈ B then σ ⟨y, hy⟩ else .openSite
  have hres : Measurable res := Measurable.of_eval fun (y : B) ↦ measurable_pi_apply y.1
  have heq : (fun ξ ↦ mbpVertAugIter n ξ x) = (fun σ ↦ mbpVertAugIter n (extCfg σ) x) ∘ res := by
    ext ξ
    exact mbpVertAugIter_congr_l1Ball fun y hy ↦ by
      have hyB : y ∈ B := mem_l1BallFinset_iff.mpr hy
      simp [res, extCfg, hyB]
  rw [heq]
  exact (measurable_of_countable _).comp hres

lemma measurableSet_eventuallyVertAugOccupied (x : ℤ × ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | EventuallyVertAugOccupied ξ x} := by
  have : {ξ : (ℤ × ℤ) → SiteState | EventuallyVertAugOccupied ξ x} =
      ⋃ n : ℕ, (fun ξ ↦ mbpVertAugIter n ξ x) ⁻¹' {.occupied} := by
    ext ξ; simp [EventuallyVertAugOccupied]
  rw [this]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_singleton SiteState.occupied).preimage (measurable_mbpVertAugIter n x)

/-! ### Product probability measure $\mathbb{P}_{p,q}$ (`main.tex:192-194`) -/

/-- Single-site probability mass function assigning weight $p$ to `occupied`, $q$ to `closed`, and
$1 - p - q$ to `openSite` whenever $0 \le p$, $0 \le q$, and $p + q \le 1$ (defaulting to
`PMF.pure .openSite` outside the simplex so `pollutedMeasure p q` is unconditionally a probability
measure). -/
noncomputable def pollutedSitePMF (p q : ℝ) : PMF SiteState := by
  classical
  exact if h : 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 then
    PMF.ofFintype
      (fun s ↦ match s with
        | .occupied => ENNReal.ofReal p
        | .closed => ENNReal.ofReal q
        | .openSite => ENNReal.ofReal (1 - p - q))
      (by
        rcases h with ⟨hp, hq, hpq⟩
        have hfintype : (Finset.univ : Finset SiteState) = {.closed, .openSite, .occupied} := rfl
        rw [hfintype]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          or_self, not_false_eq_true, Finset.sum_singleton]
        rw [← ENNReal.ofReal_add (by linarith) hp, ← ENNReal.ofReal_add hq (by linarith)]
        have : q + (1 - p - q + p) = 1 := by ring
        rw [this, ENNReal.ofReal_one])
  else
    PMF.pure .openSite

/-- Single-site probability measure on `SiteState` with parameters $(p, q)$. -/
noncomputable def pollutedSiteMeasure (p q : ℝ) : Measure SiteState :=
  (pollutedSitePMF p q).toMeasure

instance instIsProbabilityMeasurePollutedSiteMeasure (p q : ℝ) :
    IsProbabilityMeasure (pollutedSiteMeasure p q) := by
  unfold pollutedSiteMeasure; infer_instance

/-- The infinite product probability measure $\mathbb{P}_{p,q}$ on $(\mathbb{Z} \times \mathbb{Z})
\to \mathrm{SiteState}$ (`main.tex:192-194`). -/
noncomputable def pollutedMeasure (p q : ℝ) : Measure ((ℤ × ℤ) → SiteState) :=
  Measure.infinitePi fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q

lemma pollutedMeasure_def (p q : ℝ) :
    pollutedMeasure p q = Measure.infinitePi fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q := by rfl

instance instIsProbabilityMeasurePollutedMeasure (p q : ℝ) :
    IsProbabilityMeasure (pollutedMeasure p q) := by
  unfold pollutedMeasure; infer_instance

/-- Probability $\mathbb{P}_{p,q}((0,0)\text{ is eventually occupied})$ (`main.tex:254`, `266`). -/
noncomputable def originOccProb (p q : ℝ) : ℝ :=
  (pollutedMeasure p q).real {ξ | EventuallyOccupied ξ (0, 0)}

lemma originOccProb_def (p q : ℝ) :
    originOccProb p q = (pollutedMeasure p q).real {ξ | EventuallyOccupied ξ (0, 0)} := by rfl

/-- Probability $\mathbb{P}_{p,q}((0,0)\text{ is eventually occupied})$ under the vertical-pair
augmented dynamics (`main.tex:516-518`). -/
noncomputable def originVertAugOccProb (p q : ℝ) : ℝ :=
  (pollutedMeasure p q).real {ξ | EventuallyVertAugOccupied ξ (0, 0)}

lemma originVertAugOccProb_def (p q : ℝ) :
    originVertAugOccProb p q =
      (pollutedMeasure p q).real {ξ | EventuallyVertAugOccupied ξ (0, 0)} := by rfl

lemma originOccProb_le_vertAug (p q : ℝ) :
    originOccProb p q ≤ originVertAugOccProb p q :=
  measureReal_mono fun _ h ↦ h.to_vertAug

/-! ### Single-site and finite cylinder probability formulas -/

lemma pollutedSiteMeasure_real_occupied {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedSiteMeasure p q).real {.occupied} = p := by
  have hcond : 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 := ⟨hp, hq, hpq⟩
  simp [pollutedSiteMeasure, pollutedSitePMF, hcond, Measure.real, ENNReal.toReal_ofReal hp]

lemma pollutedSiteMeasure_real_closed {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedSiteMeasure p q).real {.closed} = q := by
  have hcond : 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 := ⟨hp, hq, hpq⟩
  simp [pollutedSiteMeasure, pollutedSitePMF, hcond, Measure.real, ENNReal.toReal_ofReal hq]

lemma pollutedSiteMeasure_real_openSite {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    (pollutedSiteMeasure p q).real {.openSite} = 1 - p - q := by
  have hcond : 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1 := ⟨hp, hq, hpq⟩
  simp [pollutedSiteMeasure, pollutedSitePMF, hcond, Measure.real,
    ENNReal.toReal_ofReal (show 0 ≤ 1 - p - q by linarith)]

lemma pollutedSiteMeasure_real_compl_occupied {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    (pollutedSiteMeasure p q).real ({.occupied}ᶜ : Set SiteState) = 1 - p := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
    pollutedSiteMeasure_real_occupied hp hq hpq]

lemma pollutedSiteMeasure_real_compl_closed {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    (pollutedSiteMeasure p q).real ({.closed}ᶜ : Set SiteState) = 1 - q := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _),
    pollutedSiteMeasure_real_closed hp hq hpq]

/-- Coordinate evaluation at site $x$ under `pollutedMeasure p q` has distribution
`pollutedSiteMeasure p q`. -/
lemma pollutedMeasure_real_eval {p q : ℝ} (x : ℤ × ℤ) (A : Set SiteState) :
    (pollutedMeasure p q).real {ξ | ξ x ∈ A} = (pollutedSiteMeasure p q).real A := by
  have hmap : (pollutedMeasure p q).map (fun ξ ↦ ξ x) = pollutedSiteMeasure p q := by
    simpa [pollutedMeasure] using
      Measure.infinitePi_map_eval (μ := fun _ : ℤ × ℤ ↦ pollutedSiteMeasure p q) x
  rw [← hmap, map_measureReal_apply (measurable_pi_apply x) (MeasurableSpace.measurableSet_top)]
  rfl

/-- Product formula for finite cylinder events $\bigcap_{x \in S} \{\xi(x) \in A(x)\}$ under
`pollutedMeasure p q`. -/
lemma pollutedMeasure_real_cylinder (p q : ℝ) (S : Finset (ℤ × ℤ))
    (A : (ℤ × ℤ) → Set SiteState) :
    (pollutedMeasure p q).real {ξ | ∀ x ∈ S, ξ x ∈ A x} =
      ∏ x ∈ S, (pollutedSiteMeasure p q).real (A x) := by
  have hdisj : (S : Set (ℤ × ℤ)).Pairwise
      (Function.onFun Disjoint fun x : ℤ × ℤ ↦ ({x} : Set (ℤ × ℤ))) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ x ∈ S,
      MeasurableSet[TauCeti.Probability.blockSigma
        (fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) ({x} : Set (ℤ × ℤ))] {ξ | ξ x ∈ A x} :=
    fun x _ ↦ (MeasurableSpace.measurableSet_top (s := A x)).preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ξ : (ℤ × ℤ) → SiteState) ↦ ξ i) (Set.mem_singleton x))
  rw [show {ξ : (ℤ × ℤ) → SiteState | ∀ x ∈ S, ξ x ∈ A x} = ⋂ x ∈ S, {ξ | ξ x ∈ A x} by ext; simp,
    pollutedMeasure_def,
    ProbabilityTheory.infinitePi_measureReal_biInter_eq_prod _ hdisj hmeas]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact pollutedMeasure_real_eval x (A x)

lemma pollutedMeasure_real_all_not_occupied {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | ∀ x ∈ S, ξ x ≠ .occupied} = (1 - p) ^ S.card := by
  simpa [Set.mem_compl_iff, Set.mem_singleton_iff,
    pollutedSiteMeasure_real_compl_occupied hp hq hpq] using
    pollutedMeasure_real_cylinder p q S (fun _ ↦ ({.occupied}ᶜ : Set SiteState))

lemma pollutedMeasure_real_all_not_closed {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | ∀ x ∈ S, ξ x ≠ .closed} = (1 - q) ^ S.card := by
  simpa [Set.mem_compl_iff, Set.mem_singleton_iff,
    pollutedSiteMeasure_real_compl_closed hp hq hpq] using
    pollutedMeasure_real_cylinder p q S (fun _ ↦ ({.closed}ᶜ : Set SiteState))

lemma pollutedMeasure_real_all_occupied {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | ∀ x ∈ S, ξ x = .occupied} = p ^ S.card := by
  simpa [Set.mem_singleton_iff, pollutedSiteMeasure_real_occupied hp hq hpq] using
    pollutedMeasure_real_cylinder p q S (fun _ ↦ ({.occupied} : Set SiteState))

lemma pollutedMeasure_real_all_closed {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (S : Finset (ℤ × ℤ)) :
    (pollutedMeasure p q).real {ξ | ∀ x ∈ S, ξ x = .closed} = q ^ S.card := by
  simpa [Set.mem_singleton_iff, pollutedSiteMeasure_real_closed hp hq hpq] using
    pollutedMeasure_real_cylinder p q S (fun _ ↦ ({.closed} : Set SiteState))

lemma originVertAugOccProb_zero_left {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    originVertAugOccProb 0 q = 0 := by
  have hsub : {ξ : (ℤ × ℤ) → SiteState | EventuallyVertAugOccupied ξ (0, 0)} ⊆
      ⋃ x : ℤ × ℤ, {ξ | ξ x = .occupied} := by
    intro ξ hocc
    by_contra hnone
    have hnone' : ∀ x : ℤ × ℤ, ξ x ≠ .occupied := by simpa using hnone
    have hempty : {x | EventuallyVertAugOccupied ξ x} ⊆ (∅ : Set (ℤ × ℤ)) :=
      eventuallyVertAugOccupied_subset_of_closed (fun x hx ↦ absurd hx (hnone' x))
        (fun _ _ h ↦ h.elim (fun ⟨hh, _⟩ ↦ hh.elim id id) (fun ⟨hs, _⟩ ↦ hs))
    exact hempty hocc
  have h0 : ∀ x : ℤ × ℤ, (pollutedMeasure 0 q) {ξ | ξ x = .occupied} = 0 := by
    intro x
    have hr : (pollutedMeasure 0 q).real {ξ | ξ x = .occupied} = 0 := by
      have hev := pollutedMeasure_real_eval (p := 0) (q := q) x ({.occupied} : Set SiteState)
      simpa [pollutedSiteMeasure_real_occupied le_rfl hq0 (by linarith)] using hev
    exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hr
  have hunion : (pollutedMeasure 0 q) (⋃ x : ℤ × ℤ, {ξ | ξ x = .occupied}) = 0 :=
    measure_iUnion_null h0
  have hzero : (pollutedMeasure 0 q) {ξ | EventuallyVertAugOccupied ξ (0, 0)} = 0 :=
    measure_mono_null hsub hunion
  simp [originVertAugOccProb, Measure.real, hzero]

lemma originOccProb_zero_left {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    originOccProb 0 q = 0 :=
  le_antisymm
    ((originOccProb_le_vertAug 0 q).trans_eq (originVertAugOccProb_zero_left hq0 hq1))
    measureReal_nonneg

/-! ### Section 3 good-box partition and conditions `(G1)`–`(G6)` (`main.tex:540-557`) -/

/-- Side length $N = \lfloor n p^{-1} \log(1/p) \rfloor$ of the square boxes $B_z$ in Section 3
(`main.tex:540`). -/
noncomputable def goodBoxSide (n p : ℝ) : ℕ :=
  ⌊n * p⁻¹ * Real.log p⁻¹⌋₊

lemma goodBoxSide_def (n p : ℝ) : goodBoxSide n p = ⌊n * p⁻¹ * Real.log p⁻¹⌋₊ := by rfl

/-- Strip thickness $H_1 = \lfloor n^2 p^{-1} \rfloor$ in condition `(G4)` (`main.tex:550`). -/
noncomputable def goodStripHeight (n p : ℝ) : ℕ :=
  ⌊n ^ 2 * p⁻¹⌋₊

lemma goodStripHeight_def (n p : ℝ) : goodStripHeight n p = ⌊n ^ 2 * p⁻¹⌋₊ := by rfl

/-- Occupied-interval length $L_3 = \lfloor 3 p^{-1} \log(1/p) \rfloor$ in condition `(G3)`
(`main.tex:547`). -/
noncomputable def goodIntervalLen (p : ℝ) : ℕ :=
  ⌊3 * p⁻¹ * Real.log p⁻¹⌋₊

lemma goodIntervalLen_def (p : ℝ) : goodIntervalLen p = ⌊3 * p⁻¹ * Real.log p⁻¹⌋₊ := by rfl

/-- Cross/exclusion radius $r = \lceil n / p \rceil$ in conditions `(G1)`, `(G2)`, `(G5)`
(`main.tex:544-553`, `629`). -/
noncomputable def goodRadius (n p : ℝ) : ℕ :=
  ⌈n / p⌉₊

lemma goodRadius_def (n p : ℝ) : goodRadius n p = ⌈n / p⌉₊ := by rfl

/-- Square box $B_z = N z + [0, N - 1]^2$ for $z \in \mathbb{Z}^2$ (`main.tex:540`). -/
noncomputable def goodBox (n p : ℝ) (z : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  let N := goodBoxSide n p
  rectFinset ((N : ℤ) * z.1) ((N : ℤ) * z.2) N N

lemma goodBox_def (n p : ℝ) (z : ℤ × ℤ) :
    goodBox n p z =
      rectFinset ((goodBoxSide n p : ℤ) * z.1) ((goodBoxSide n p : ℤ) * z.2)
        (goodBoxSide n p) (goodBoxSide n p) := by rfl

/-- Conditions `(G1)`–`(G6)` (`main.tex:541-557`) for an $N \times N$ square box $S =
\mathrm{rectFinset}\,x_0\,y_0\,N\,N$ with $N = \mathrm{goodBoxSide}\,n\,p$. Condition `(G4)` covers
both horizontal ($N \times H_1$) and vertical ($H_1 \times N$) strips included in $S$ so the
predicate is $D_4$-invariant (`main.tex:628`). -/
structure IsGoodSquare (n p : ℝ) (x₀ y₀ : ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop where
  /-- `(G1)` No two distinct closed sites in $S$ are within $\ell^\infty$-distance
  $2\lceil n/p\rceil$. -/
  g1 : ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
    ∀ v ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
    u ≠ v → ξ u = .closed → ξ v = .closed → 2 * goodRadius n p < lInfDistZ2 u v
  /-- `(G2)` Every closed site $x \in S$ has an initially occupied site in each of the four lattice
  directions within distance $\lceil n/p\rceil$ and inside $S$. -/
  g2 : ∀ x ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p), ξ x = .closed →
    (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
      (x.1 + (d : ℤ), x.2) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) ∧
      ξ (x.1 + (d : ℤ), x.2) = .occupied) ∧
    (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
      (x.1 - (d : ℤ), x.2) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) ∧
      ξ (x.1 - (d : ℤ), x.2) = .occupied) ∧
    (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
      (x.1, x.2 + (d : ℤ)) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) ∧
      ξ (x.1, x.2 + (d : ℤ)) = .occupied) ∧
    (∃ d ∈ Finset.Icc (1 : ℕ) (goodRadius n p),
      (x.1, x.2 - (d : ℤ)) ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) ∧
      ξ (x.1, x.2 - (d : ℤ)) = .occupied)
  /-- `(G3)` Every horizontal and vertical interval of length $\lfloor 3 p^{-1}\log p^{-1}\rfloor$
  included in $S$ contains an initially occupied site. -/
  g3 : 1 ≤ goodIntervalLen p →
    (∀ x y : ℤ, rectFinset x y (goodIntervalLen p) 1 ⊆
        rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) →
      ∃ u ∈ rectFinset x y (goodIntervalLen p) 1, ξ u = .occupied) ∧
    (∀ x y : ℤ, rectFinset x y 1 (goodIntervalLen p) ⊆
        rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) →
      ∃ u ∈ rectFinset x y 1 (goodIntervalLen p), ξ u = .occupied)
  /-- `(G4)` Every axis-aligned strip of dimensions $N \times H_1$ or $H_1 \times N$ included in $S$
  contains at most $n / 4$ closed sites. -/
  g4 : 1 ≤ goodBoxSide n p → 1 ≤ goodStripHeight n p →
    (∀ x y : ℤ, rectFinset x y (goodBoxSide n p) (goodStripHeight n p) ⊆
        rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) →
      (((rectFinset x y (goodBoxSide n p) (goodStripHeight n p)).filter
        fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4) ∧
    (∀ x y : ℤ, rectFinset x y (goodStripHeight n p) (goodBoxSide n p) ⊆
        rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p) →
      (((rectFinset x y (goodStripHeight n p) (goodBoxSide n p)).filter
        fun u ↦ ξ u = .closed).card : ℝ) ≤ n / 4)
  /-- `(G5)` No closed site in $S$ lies within $\ell^\infty$-distance $2\lceil n/p\rceil$ of the
  inner boundary of $S$. -/
  g5 : ∀ x ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p), ξ x = .closed →
    x₀ + 2 * (goodRadius n p : ℤ) < x.1 ∧
    x.1 + 2 * (goodRadius n p : ℤ) < x₀ + (goodBoxSide n p : ℤ) - 1 ∧
    y₀ + 2 * (goodRadius n p : ℤ) < x.2 ∧
    x.2 + 2 * (goodRadius n p : ℤ) < y₀ + (goodBoxSide n p : ℤ) - 1
  /-- `(G6)` Every row and every column within $S$ contains at most one closed site. -/
  g6 : ∀ u ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
    ∀ v ∈ rectFinset x₀ y₀ (goodBoxSide n p) (goodBoxSide n p),
    ξ u = .closed → ξ v = .closed → (u.1 = v.1 ∨ u.2 = v.2) → u = v

/-- Whether lattice box $B_z$ is good (`main.tex:541-557`). -/
def IsGoodBox (n p : ℝ) (z : ℤ × ℤ) (ξ : (ℤ × ℤ) → SiteState) : Prop :=
  IsGoodSquare n p ((goodBoxSide n p : ℤ) * z.1) ((goodBoxSide n p : ℤ) * z.2) ξ

lemma isGoodBox_iff (n p : ℝ) (z : ℤ × ℤ) (ξ : (ℤ × ℤ) → SiteState) :
    IsGoodBox n p z ξ ↔
      IsGoodSquare n p ((goodBoxSide n p : ℤ) * z.1) ((goodBoxSide n p : ℤ) * z.2) ξ := by rfl

end Papers.arxiv_2503_15746
