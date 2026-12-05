module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.Circuits

/-!
# Rectangles and the Adversarial Cover Game for SDNNF Lower Bounds

Formalization of combinatorial rectangles, rectangle covers, the Charlotte–Adam adversarial
rectangle-cover game, and the linear upper bounds relating the adversarial cover number `R_a(f)`
to SDNNF and complete SDNNF circuit size from Section 4.2 (`\label{section:lower_bounds}`) of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 1020–1044):

1. **Combinatorial rectangles and rectangle covers**: `IsRectangle`, `IsRectangle.paste`, and
   `IsRectangleCover`.
2. **Adversarial rectangle-cover game**: `CharlotteCanCoverIn`, `adversarialCoverNum` (`R_a(f)`),
   existence of winning strategies (`charlotteCanCoverIn_adversarialCoverNum`), and the general
   model-counting lower-bound principle `card_models_le_adversarialCoverNum_mul`.
3. **Full-vtree extensions and SDNNF upper bounds**: `exists_full_vtree_extension_structured`,
   `exists_full_vtree_extension_complete`, `adversarialCoverNum_le_three_mul_numGates_add_one`
   (`R_a(f) \le 3 |D| + 1` for every SDNNF `D`), and `adversarialCoverNum_le_numGates_add_one`
   (`R_a(f) \le |D| + 1` for every complete SDNNF `D`).
4. **Concrete nontrivial witnesses**: rectangle cover and exact adversarial cover number
   `R_a(\mathrm{XOR}_2) = 2` on `Fin 2`.

## Main declarations

* `Papers.«arxiv-2502.00434».IsRectangle`, `Papers.«arxiv-2502.00434».IsRectangleCover`
* `Papers.«arxiv-2502.00434».CharlotteCanCoverIn`, `Papers.«arxiv-2502.00434».adversarialCoverNum`
* `Papers.«arxiv-2502.00434».card_models_le_adversarialCoverNum_mul`
* `Papers.«arxiv-2502.00434».exists_full_vtree_extension_structured`,
  `Papers.«arxiv-2502.00434».exists_full_vtree_extension_complete`
* `Papers.«arxiv-2502.00434».adversarialCoverNum_le_three_mul_numGates_add_one`,
  `Papers.«arxiv-2502.00434».adversarialCoverNum_le_numGates_add_one`

## Source correspondence

* `\label{section:lower_bounds}` (Definitions of Rectangle, Rectangle Cover, and `R_a(f)`) —
  `IsRectangle`, `IsRectangleCover`, `CharlotteCanCoverIn`, `adversarialCoverNum`.
* `\label{theorem:adversarialLowerBound}` — `adversarialCoverNum_le_three_mul_numGates_add_one`,
  `adversarialCoverNum_le_numGates_add_one` (with the `2^{R_a(f)}` counterexample on
  `F_{K_{150}, 3}` established in `Papers.«arxiv-2502.00434».LowerBounds`).

## Formalization notes

* In `\label{theorem:adversarialLowerBound}` (`arXiv:2502.00434`, line 1041), the size lower
  bound for complete DNNF circuits is printed as `2^{R_a(f)}` instead of a linear function of
  `R_a(f)`. Here we prove the sharp linear upper bounds `R_a(f) \le 3 |D| + 1` for arbitrary
  SDNNFs (`adversarialCoverNum_le_three_mul_numGates_add_one`) and `R_a(f) \le |D| + 1` for
  complete SDNNFs (`adversarialCoverNum_le_numGates_add_one`), which suffice for the
  `(n/k)^{\Omega(k)}` d-SDNNF size lower bound in `\label{theorem:lowerBound}`.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Rectangles and Rectangle Covers -/

section Rectangles

/-- A Boolean function `r : (V → Bool) → Bool` is a rectangle with respect to `(X₁, X₂)` if it
factors as `ρ₁ ∧ ρ₂` where `ρ₁` depends only on `X₁` and `ρ₂` depends only on `X₂`. -/
def IsRectangle {V : Type*} (X₁ X₂ : Set V) (r : (V → Bool) → Bool) : Prop :=
  ∃ ρ₁ ρ₂ : (V → Bool) → Bool,
    (∀ α β, (∀ v ∈ X₁, α v = β v) → ρ₁ α = ρ₁ β) ∧
    (∀ α β, (∀ v ∈ X₂, α v = β v) → ρ₂ α = ρ₂ β) ∧
    (∀ α, r α = (ρ₁ α && ρ₂ α))

lemma isRectangle_def {V : Type*} (X₁ X₂ : Set V) (r : (V → Bool) → Bool) :
    IsRectangle X₁ X₂ r =
      (∃ ρ₁ ρ₂ : (V → Bool) → Bool,
        (∀ α β, (∀ v ∈ X₁, α v = β v) → ρ₁ α = ρ₁ β) ∧
        (∀ α β, (∀ v ∈ X₂, α v = β v) → ρ₂ α = ρ₂ β) ∧
        (∀ α, r α = (ρ₁ α && ρ₂ α))) := by rfl

@[simp, grind =]
lemma isRectangle_iff {V : Type*} {X₁ X₂ : Set V} {r : (V → Bool) → Bool} :
    IsRectangle X₁ X₂ r ↔
      ∃ ρ₁ ρ₂ : (V → Bool) → Bool,
        (∀ α β, (∀ v ∈ X₁, α v = β v) → ρ₁ α = ρ₁ β) ∧
        (∀ α β, (∀ v ∈ X₂, α v = β v) → ρ₂ α = ρ₂ β) ∧
        (∀ α, r α = (ρ₁ α && ρ₂ α)) := by rfl

/-- Symmetry of `IsRectangle` under swapping `(X₁, X₂)`. -/
theorem IsRectangle.symm {V : Type*} {X₁ X₂ : Set V} {r : (V → Bool) → Bool}
    (hr : IsRectangle X₁ X₂ r) : IsRectangle X₂ X₁ r :=
  let ⟨ρ₁, ρ₂, h₁, h₂, hconj⟩ := hr
  ⟨ρ₂, ρ₁, h₂, h₁, fun α ↦ (hconj α).trans (Bool.and_comm _ _)⟩

/-- Monotonicity of `IsRectangle` under enlarging the variable sets `X₁ ⊆ Y₁` and `X₂ ⊆ Y₂`. -/
theorem IsRectangle.mono {V : Type*} {X₁ X₂ Y₁ Y₂ : Set V} {r : (V → Bool) → Bool}
    (h1 : X₁ ⊆ Y₁) (h2 : X₂ ⊆ Y₂) (hr : IsRectangle X₁ X₂ r) : IsRectangle Y₁ Y₂ r :=
  let ⟨ρ₁, ρ₂, h₁, h₂, hconj⟩ := hr
  ⟨ρ₁, ρ₂, fun α β h ↦ h₁ α β fun v hv ↦ h v (h1 hv),
    fun α β h ↦ h₂ α β fun v hv ↦ h v (h2 hv), hconj⟩

/-- Pointwise conjunction `ρ₁ ∧ ρ₂` of functions depending on `X₁` and `X₂` is a rectangle. -/
theorem IsRectangle.of_conj {V : Type*} {X₁ X₂ : Set V} {ρ₁ ρ₂ : (V → Bool) → Bool}
    (h1 : ∀ α β, (∀ v ∈ X₁, α v = β v) → ρ₁ α = ρ₁ β)
    (h2 : ∀ α β, (∀ v ∈ X₂, α v = β v) → ρ₂ α = ρ₂ β) :
    IsRectangle X₁ X₂ (fun α ↦ ρ₁ α && ρ₂ α) :=
  ⟨ρ₁, ρ₂, h1, h2, fun _ ↦ rfl⟩

/-- Any Boolean function depending only on `X₂` is a rectangle with respect to `(X₁, X₂)`. -/
theorem IsRectangle.of_depends_right {V : Type*} (X₁ : Set V) {X₂ : Set V}
    {r : (V → Bool) → Bool} (h2 : ∀ α β, (∀ v ∈ X₂, α v = β v) → r α = r β) :
    IsRectangle X₁ X₂ r :=
  ⟨fun _ ↦ true, r, fun _ _ _ ↦ rfl, h2, fun _ ↦ by simp⟩

/-- Any Boolean function depending only on `X₁` is a rectangle with respect to `(X₁, X₂)`. -/
theorem IsRectangle.of_depends_left {V : Type*} {X₁ : Set V} (X₂ : Set V)
    {r : (V → Bool) → Bool} (h1 : ∀ α β, (∀ v ∈ X₁, α v = β v) → r α = r β) :
    IsRectangle X₁ X₂ r :=
  (IsRectangle.of_depends_right X₂ h1).symm

/-- Indicator of a single assignment `α₀` is a rectangle with respect to any `(X₁, X₁ᶜ)`. -/
theorem IsRectangle.singleton {V : Type*} [Fintype V] (X₁ : Set V) (α₀ : V → Bool) :
    IsRectangle X₁ X₁ᶜ (fun α ↦ by classical exact decide (α = α₀)) := by
  classical
  refine ⟨fun α ↦ decide (∀ v ∈ X₁, α v = α₀ v),
    fun α ↦ decide (∀ v ∈ X₁ᶜ, α v = α₀ v), ?_, ?_, fun α ↦ ?_⟩
  · intro β γ h; exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨fun hb v hv ↦ (h v hv).symm.trans (hb v hv),
        fun hg v hv ↦ (h v hv).trans (hg v hv)⟩)
  · intro β γ h; exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨fun hb v hv ↦ (h v hv).symm.trans (hb v hv),
        fun hg v hv ↦ (h v hv).trans (hg v hv)⟩)
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · rintro ⟨h1, h2⟩; ext v; by_cases hv : v ∈ X₁ <;> [exact h1 v hv; exact h2 v hv]

/-- Rectangular pasting property: if `r` is a rectangle with respect to `(X₁, X₁ᶜ)` accepting
`α` and `β`, then `r` accepts the assignment agreeing with `α` on `X₁` and `β` on `X₁ᶜ`. -/
theorem IsRectangle.paste {V : Type*} (X₁ : Set V) [DecidablePred (· ∈ X₁)]
    {r : (V → Bool) → Bool} (hr : IsRectangle X₁ X₁ᶜ r) {α β : V → Bool}
    (hα : r α = true) (hβ : r β = true) :
    r (fun v ↦ if v ∈ X₁ then α v else β v) = true := by
  rcases hr with ⟨ρ₁, ρ₂, h1, h2, hconj⟩
  have hα' := hconj α ▸ hα
  have hβ' := hconj β ▸ hβ
  rw [Bool.and_eq_true] at hα' hβ'
  rw [hconj, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [← hα'.1]; exact h1 _ α fun v hv ↦ by split_ifs; rfl
  · rw [← hβ'.2]; exact h2 _ β fun v hv ↦ by split_ifs with h <;> [exact (hv h).elim; rfl]

/-- A finite rectangle cover of `f` is a finite collection `R` of rectangles with respect to
bipartitions of `V` whose disjunction equals `f`. -/
def IsRectangleCover {V : Type*} (f : (V → Bool) → Bool)
    (R : Set ((V → Bool) → Bool)) : Prop :=
  R.Finite ∧
  (∀ r ∈ R, ∃ X₁ X₂, Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧ IsRectangle X₁ X₂ r) ∧
  (∀ α, f α = true ↔ ∃ r ∈ R, r α = true)

lemma isRectangleCover_def {V : Type*} (f : (V → Bool) → Bool)
    (R : Set ((V → Bool) → Bool)) :
    IsRectangleCover f R =
      (R.Finite ∧
      (∀ r ∈ R, ∃ X₁ X₂, Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧ IsRectangle X₁ X₂ r) ∧
      (∀ α, f α = true ↔ ∃ r ∈ R, r α = true)) := by rfl

@[simp, grind =]
lemma isRectangleCover_iff {V : Type*} {f : (V → Bool) → Bool}
    {R : Set ((V → Bool) → Bool)} :
    IsRectangleCover f R ↔
      R.Finite ∧
      (∀ r ∈ R, ∃ X₁ X₂, Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧ IsRectangle X₁ X₂ r) ∧
      (∀ α, f α = true ↔ ∃ r ∈ R, r α = true) := by rfl

end Rectangles

/-! ### 2. The Charlotte–Adam Adversarial Cover Game -/

section AdversarialGame

/-- `CharlotteCanCoverIn f covered m` holds when Charlotte has a winning strategy from the set of
already covered assignments `covered` to finish covering all models of `f` in at most `m` rounds
against every vtree-cut choice of Adam. -/
def CharlotteCanCoverIn {V : Type*} [Fintype V] (f : (V → Bool) → Bool)
    (covered : Set (V → Bool)) : ℕ → Prop
  | 0 => ∀ α, f α = true → α ∈ covered
  | m + 1 =>
    (∀ α, f α = true → α ∈ covered) ∨
    ∃ (α : V → Bool) (τ : Vtree V),
      f α = true ∧ α ∉ covered ∧ τ.IsFullOver ∧
      ∀ p ∈ τ.ValidPos, ∃ r : (V → Bool) → Bool,
        IsRectangle (τ.posVars p) (τ.posVars p)ᶜ r ∧
        r α = true ∧ (∀ β, r β = true → f β = true) ∧
        CharlotteCanCoverIn f (covered ∪ {β | r β = true}) m

@[simp, grind =]
lemma charlotteCanCoverIn_zero {V : Type*} [Fintype V] {f : (V → Bool) → Bool}
    {covered : Set (V → Bool)} :
    CharlotteCanCoverIn f covered 0 ↔ ∀ α, f α = true → α ∈ covered := by rfl

lemma charlotteCanCoverIn_succ {V : Type*} [Fintype V] {f : (V → Bool) → Bool}
    {covered : Set (V → Bool)} {m : ℕ} :
    CharlotteCanCoverIn f covered (m + 1) ↔
      (∀ α, f α = true → α ∈ covered) ∨
      ∃ (α : V → Bool) (τ : Vtree V),
        f α = true ∧ α ∉ covered ∧ τ.IsFullOver ∧
        ∀ p ∈ τ.ValidPos, ∃ r : (V → Bool) → Bool,
          IsRectangle (τ.posVars p) (τ.posVars p)ᶜ r ∧
          r α = true ∧ (∀ β, r β = true → f β = true) ∧
          CharlotteCanCoverIn f (covered ∪ {β | r β = true}) m := by rfl

/-- Monotonicity of `CharlotteCanCoverIn` in the round budget `m ≤ m'`. -/
theorem CharlotteCanCoverIn.mono {V : Type*} [Fintype V] {f : (V → Bool) → Bool}
    {covered : Set (V → Bool)} {m m' : ℕ} (hm : m ≤ m')
    (h : CharlotteCanCoverIn f covered m) : CharlotteCanCoverIn f covered m' := by
  induction m generalizing covered m' with
  | zero => cases m' <;> [exact h; exact .inl h]
  | succ m ih =>
    cases m' with
    | zero => omega
    | succ m' =>
      exact h.imp id fun ⟨α, τ, hα, hnc, hτ, hstep⟩ ↦ ⟨α, τ, hα, hnc, hτ, fun p hp ↦
        let ⟨r, hr, hrα, hrf, hrec⟩ := hstep p hp
        ⟨r, hr, hrα, hrf, ih (Nat.le_of_succ_le_succ hm) hrec⟩⟩

private noncomputable def uncoveredFinset {V : Type*} [Fintype V]
    (f : (V → Bool) → Bool) (covered : Set (V → Bool)) : Finset (V → Bool) := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  exact @Finset.filter (V → Bool) (fun α ↦ f α = true ∧ α ∉ covered)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_uncoveredFinset {V : Type*} [Fintype V]
    {f : (V → Bool) → Bool} {covered : Set (V → Bool)} {α : V → Bool} :
    α ∈ uncoveredFinset f covered ↔ f α = true ∧ α ∉ covered := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  unfold uncoveredFinset
  exact (@Finset.mem_filter (V → Bool) _ (fun _ ↦ Classical.propDecidable _) Finset.univ α).trans
    (and_iff_right (Finset.mem_univ α))

private lemma card_uncoveredFinset_le {V : Type*} [Fintype V]
    (f : (V → Bool) → Bool) (covered : Set (V → Bool)) :
    (uncoveredFinset f covered).card ≤ 2 ^ Fintype.card V := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  unfold uncoveredFinset
  exact (Finset.card_le_card (@Finset.filter_subset (V → Bool) _
    (fun _ ↦ Classical.propDecidable _) Finset.univ)).trans (by simp)

private lemma charlotteCanCoverIn_of_card_le {V : Type*} [Fintype V] [Nonempty V]
    (f : (V → Bool) → Bool) (m : ℕ) :
    ∀ covered : Set (V → Bool), (uncoveredFinset f covered).card ≤ m →
      CharlotteCanCoverIn f covered m := by
  induction m with
  | zero =>
    intro covered hcard α hα
    by_contra hnc
    have := Finset.card_pos.mpr ⟨α, mem_uncoveredFinset.mpr ⟨hα, hnc⟩⟩; omega
  | succ m ih =>
    intro covered hcard; classical
    by_cases hall : ∀ α, f α = true → α ∈ covered
    · exact .inl hall
    · push Not at hall; obtain ⟨α, hα, hnc⟩ := hall
      let l : List V := (Finset.univ : Finset V).toList
      have hl_ne : l ≠ [] := fun h ↦ by
        obtain ⟨v₀⟩ := ‹Nonempty V›
        exact List.not_mem_nil (h ▸ Finset.mem_toList.mpr (Finset.mem_univ v₀) : v₀ ∈ [])
      let τ : Vtree V := Vtree.ofList l hl_ne
      have hτ : τ.IsFullOver := ⟨Vtree.isValid_ofList hl_ne (Finset.nodup_toList _), fun v ↦ by
        rw [Vtree.vars_ofList]; exact Finset.mem_toList.mpr (Finset.mem_univ v)⟩
      refine .inr ⟨α, τ, hα, hnc, hτ, fun p _ ↦ ?_⟩
      let r : (V → Bool) → Bool := fun β ↦ decide (β = α)
      refine ⟨r, IsRectangle.singleton (τ.posVars p) α, by simp [r],
        fun β hβ ↦ (by simpa [r] using hβ : β = α) ▸ hα, ih _ ?_⟩
      have hlt : (uncoveredFinset f (covered ∪ {β | r β = true})).card <
          (uncoveredFinset f covered).card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset
          (fun β hβ ↦ by
            rw [mem_uncoveredFinset] at hβ ⊢; exact ⟨hβ.1, fun hc ↦ hβ.2 (.inl hc)⟩) |>.mpr
          ⟨α, mem_uncoveredFinset.mpr ⟨hα, hnc⟩, by rw [mem_uncoveredFinset]; simp [r]⟩)
      omega

/-- Minimum number of rounds `R_a(f)` needed by Charlotte in the adversarial rectangle-cover game
on `f`. -/
noncomputable def adversarialCoverNum {V : Type*} [Fintype V] (f : (V → Bool) → Bool) : ℕ :=
  sInf {m | CharlotteCanCoverIn f ∅ m}

lemma adversarialCoverNum_def {V : Type*} [Fintype V] (f : (V → Bool) → Bool) :
    adversarialCoverNum f = sInf {m | CharlotteCanCoverIn f ∅ m} := by rfl

/-- Over a nonempty finite variable set, Charlotte has a winning strategy in `adversarialCoverNum f`
rounds. -/
theorem charlotteCanCoverIn_adversarialCoverNum {V : Type*} [Fintype V] [Nonempty V]
    (f : (V → Bool) → Bool) : CharlotteCanCoverIn f ∅ (adversarialCoverNum f) := by
  rw [adversarialCoverNum_def]
  exact Nat.sInf_mem (s := {m | CharlotteCanCoverIn f ∅ m})
    ⟨2 ^ Fintype.card V, charlotteCanCoverIn_of_card_le f _ ∅ (card_uncoveredFinset_le f ∅)⟩

/-- Any winning round budget `m` for Charlotte bounds `adversarialCoverNum f` from above. -/
theorem adversarialCoverNum_le {V : Type*} [Fintype V] {f : (V → Bool) → Bool} {m : ℕ}
    (h : CharlotteCanCoverIn f ∅ m) : adversarialCoverNum f ≤ m := Nat.sInf_le h

private lemma card_uncovered_le_mul_of_charlotteCanCoverIn {V : Type*} [Fintype V] [DecidableEq V]
    {f : (V → Bool) → Bool} {B : ℕ}
    (hadam : ∀ (α : V → Bool) (τ : Vtree V), f α = true → τ.IsFullOver →
      ∃ p ∈ τ.ValidPos, ∀ r : (V → Bool) → Bool,
        IsRectangle (τ.posVars p) (τ.posVars p)ᶜ r →
        r α = true → (∀ β, r β = true → f β = true) →
        (Finset.univ.filter fun β ↦ r β = true).card ≤ B) :
    ∀ (m : ℕ) (covered : Set (V → Bool)), CharlotteCanCoverIn f covered m →
      (uncoveredFinset f covered).card ≤ m * B := by
  intro m; induction m with
  | zero =>
    intro covered hcov
    have hemp : uncoveredFinset f covered = ∅ := by
      ext α; simp only [mem_uncoveredFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun hα hnc ↦ hnc (hcov α hα)
    simp [hemp]
  | succ m ih =>
    intro covered hcov
    rcases hcov with hall | ⟨α, τ, hα, _, hτ, hstep⟩
    · have hemp : uncoveredFinset f covered = ∅ := by
        ext β; simp only [mem_uncoveredFinset, Finset.notMem_empty, iff_false, not_and]
        exact fun hβ hnc ↦ hnc (hall β hβ)
      simp [hemp]
    · obtain ⟨p, hp, hpB⟩ := hadam α τ hα hτ
      obtain ⟨r, hrect, hrα, hrf, hrec⟩ := hstep p hp
      have hsub : uncoveredFinset f covered ⊆
          uncoveredFinset f (covered ∪ {β | r β = true}) ∪
            (Finset.univ.filter fun β ↦ r β = true) := fun β hβ ↦ by
        rw [mem_uncoveredFinset] at hβ
        rw [Finset.mem_union, mem_uncoveredFinset, Finset.mem_filter]
        by_cases hrβ : r β = true <;>
          [exact .inr ⟨Finset.mem_univ _, hrβ⟩; exact .inl ⟨hβ.1, fun hm ↦ hm.elim hβ.2 hrβ⟩]
      rw [Nat.succ_mul]
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add (ih _ hrec) (hpB r hrect hrα hrf))

/-- General adversarial lower-bound principle: if against every model `α` of `f` and every full
vtree `τ` over `V`, Adam can pick a valid position `p ∈ τ.ValidPos` such that every sound
rectangle with respect to `(τ.posVars p, (τ.posVars p)ᶜ)` covering `α` accepts at most `B`
assignments, then the number of models of `f` is at most `adversarialCoverNum f * B`. -/
theorem card_models_le_adversarialCoverNum_mul {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (f : (V → Bool) → Bool) (B : ℕ)
    (hadam : ∀ (α : V → Bool) (τ : Vtree V), f α = true → τ.IsFullOver →
      ∃ p ∈ τ.ValidPos, ∀ r : (V → Bool) → Bool,
        IsRectangle (τ.posVars p) (τ.posVars p)ᶜ r →
        r α = true → (∀ β, r β = true → f β = true) →
        (Finset.univ.filter fun β ↦ r β = true).card ≤ B) :
    (Finset.univ.filter fun α ↦ f α = true).card ≤ adversarialCoverNum f * B := by
  have hle := card_uncovered_le_mul_of_charlotteCanCoverIn hadam (adversarialCoverNum f) ∅
    (charlotteCanCoverIn_adversarialCoverNum f)
  have heq : Finset.univ.filter (fun α ↦ f α = true) = uncoveredFinset f ∅ := by
    ext α; simp [mem_uncoveredFinset]
  rwa [heq]

end AdversarialGame

/-! ### 3. Linear Upper Bounds for SDNNFs and Complete SDNNFs -/

section SDNNFUpperBound

private lemma disjoint_posVars_of_incomparable {V : Type*} :
    ∀ {τ : Vtree V}, τ.IsValid → ∀ {p q : List Bool},
      p ∈ τ.ValidPos → q ∈ τ.ValidPos → ¬ p <+: q → ¬ q <+: p →
      Disjoint (τ.posVars p) (τ.posVars q)
  | .leaf _, _, [], _, _, _, hpq, _ => False.elim (hpq List.nil_prefix)
  | .leaf _, _, _ :: _, _, hp, _, _, _ => by simp [Vtree.mem_validPos_iff] at hp
  | .node _ _, _, [], _, _, _, hpq, _ => False.elim (hpq List.nil_prefix)
  | .node _ _, _, _, [], _, _, _, hqp => False.elim (hqp List.nil_prefix)
  | .node l r, hτ, b₁ :: p', b₂ :: q', hp, hq, hpq, hqp => by
    rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hτ
    cases b₁ <;> cases b₂
    · simpa [Vtree.posVars_def] using disjoint_posVars_of_incomparable hτ.1
        (by simpa [Vtree.mem_validPos_iff] using hp) (by simpa [Vtree.mem_validPos_iff] using hq)
        (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
    · exact Vtree.disjoint_posVars_of_fork (p := [])
        (by rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append]; exact hτ)
        ⟨l, r, rfl⟩ ⟨p', rfl⟩ ⟨q', rfl⟩
    · exact (Vtree.disjoint_posVars_of_fork (p := [])
        (by rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append]; exact hτ)
        ⟨l, r, rfl⟩ ⟨q', rfl⟩ ⟨p', rfl⟩).symm
    · simpa [Vtree.posVars_def] using disjoint_posVars_of_incomparable hτ.2.1
        (by simpa [Vtree.mem_validPos_iff] using hp) (by simpa [Vtree.mem_validPos_iff] using hq)
        (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

private lemma extendVtreeFull {V : Type*} [Fintype V] {τ : Vtree V} (hτ : τ.IsValid)
    (rest : List V) (hrest_def : rest = (by classical
      exact (Finset.univ.filter fun v : V ↦ v ∉ τ.vars).toList))
    (hrest : rest ≠ []) : (Vtree.node τ (.ofList rest hrest)).IsFullOver := by
  classical
  subst hrest_def
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Vtree.vars_node, List.nodup_append, Vtree.vars_ofList]
    refine ⟨hτ, Finset.nodup_toList _, fun v hv₁ w hv₂ hvw ↦ ?_⟩
    subst hvw; exact (Finset.mem_filter.mp (Finset.mem_toList.mp hv₂)).2 hv₁
  · rw [Vtree.vars_node, List.mem_append, Vtree.vars_ofList]
    by_cases hv : v ∈ τ.vars
    · exact .inl hv
    · exact .inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))

/-- Any NNF circuit structured by a valid vtree `τ` over a subset of `V` is also structured by a
full vtree `τ'` over `V` obtained by attaching any missing variables as a right-linear sibling. -/
theorem exists_full_vtree_extension_structured {V : Type*} [Finite V]
    (D : NNFCircuit V) {τ : Vtree V} (hτ : τ.IsValid)
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hstr : D.IsStructuredBy τ lam) :
    ∃ (τ' : Vtree V) (lam' : Fin D.numGates → {p : List Bool // p ∈ τ'.ValidPos}),
      τ'.IsFullOver ∧ D.IsStructuredBy τ' lam' := by
  classical
  let _ := Fintype.ofFinite V
  let rest : List V := (Finset.univ.filter fun v : V ↦ v ∉ τ.vars).toList
  by_cases hrest : rest = []
  · refine ⟨τ, lam, ⟨hτ, fun v ↦ ?_⟩, hstr⟩
    by_contra hv
    have hmem : v ∈ rest := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [hrest] at hmem; exact List.not_mem_nil hmem
  · let τ' : Vtree V := .node τ (.ofList rest hrest)
    let shift : {p : List Bool // p ∈ τ.ValidPos} → {p : List Bool // p ∈ τ'.ValidPos} :=
      fun p ↦ ⟨false :: p.1, by simpa [τ', Vtree.validPos_def] using p.2⟩
    refine ⟨τ', fun g ↦ shift (lam g), extendVtreeFull hτ rest rfl hrest,
      fun g ↦ by simpa [τ', shift, Vtree.posVars_def] using hstr.1 g,
      fun g g₁ g₂ hg ↦ ⟨congrArg shift (hstr.2.1 g g₁ g₂ hg).1,
        congrArg shift (hstr.2.1 g g₁ g₂ hg).2⟩, fun g g₁ g₂ hg ↦ ?_⟩
    obtain ⟨⟨l, r, hsub⟩, hdir⟩ := hstr.2.2 g g₁ g₂ hg
    refine ⟨⟨l, r, by simpa [τ', shift] using hsub⟩, hdir.imp ?_ ?_⟩ <;>
      exact fun ⟨h1, h2⟩ ↦ ⟨List.cons_prefix_cons.mpr ⟨rfl, h1⟩,
        List.cons_prefix_cons.mpr ⟨rfl, h2⟩⟩

/-- Any NNF circuit completely structured by a valid vtree `τ` over a subset of `V` is also
completely structured by a full vtree `τ'` over `V`. -/
theorem exists_full_vtree_extension_complete {V : Type*} [Finite V]
    (D : NNFCircuit V) {τ : Vtree V} (hτ : τ.IsValid)
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hcomp : D.IsCompleteStructuredBy τ lam) :
    ∃ (τ' : Vtree V) (lam' : Fin D.numGates → {p : List Bool // p ∈ τ'.ValidPos}),
      τ'.IsFullOver ∧ D.IsCompleteStructuredBy τ' lam' := by
  classical
  let _ := Fintype.ofFinite V
  let rest : List V := (Finset.univ.filter fun v : V ↦ v ∉ τ.vars).toList
  by_cases hrest : rest = []
  · refine ⟨τ, lam, ⟨hτ, fun v ↦ ?_⟩, hcomp⟩
    by_contra hv
    have hmem : v ∈ rest := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [hrest] at hmem; exact List.not_mem_nil hmem
  · let τ' : Vtree V := .node τ (.ofList rest hrest)
    let shift : {p : List Bool // p ∈ τ.ValidPos} → {p : List Bool // p ∈ τ'.ValidPos} :=
      fun p ↦ ⟨false :: p.1, by simpa [τ', Vtree.validPos_def] using p.2⟩
    refine ⟨τ', fun g ↦ shift (lam g), extendVtreeFull hτ rest rfl hrest,
      fun g v b hg ↦ by simpa [τ', shift] using hcomp.1 g v b hg,
      fun g g₁ g₂ hg ↦ ⟨congrArg shift (hcomp.2.1 g g₁ g₂ hg).1,
        congrArg shift (hcomp.2.1 g g₁ g₂ hg).2⟩, fun g g₁ g₂ hg ↦ ?_⟩
    obtain ⟨⟨l, r, hsub⟩, hdir⟩ := hcomp.2.2 g g₁ g₂ hg
    refine ⟨⟨l, r, by simpa [τ', shift] using hsub⟩, hdir.imp ?_ ?_⟩ <;>
      exact fun ⟨h1, h2⟩ ↦ ⟨by simp [shift, h1], by simp [shift, h2]⟩

private noncomputable def evalHole {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) (α : V → Bool) (h : Fin D.numGates) : Bool := by
  classical
  exact if g = h then true else match D.gates h with
    | .const b => b
    | .lit v pos => if v ∈ S then false else if pos then α v else !(α v)
    | .and h₁ h₂ =>
      evalHole D S g α ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩ &&
        evalHole D S g α ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩
    | .or h₁ h₂ =>
      evalHole D S g α ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩ ||
        evalHole D S g α ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩
termination_by h.val

private lemma evalHole_self {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) (α : V → Bool) : evalHole D S g α g = true := by
  rw [evalHole]; simp

private lemma evalHole_congr_on_compl {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) {α β : V → Bool} (h : Fin D.numGates)
    (hcongr : ∀ v ∉ S, α v = β v) :
    evalHole D S g α h = evalHole D S g β h := by
  classical
  rw [evalHole, evalHole]
  split_ifs with hgh
  · rfl
  · match hg : D.gates h with
    | .const b => rfl
    | .lit v pos =>
      dsimp only
      by_cases hv : v ∈ S <;> [simp only [hv, ↓reduceIte]; simp only [hv, ↓reduceIte, hcongr v hv]]
    | .and h₁ h₂ =>
      dsimp only
      rw [evalHole_congr_on_compl D S g ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩ hcongr,
        evalHole_congr_on_compl D S g ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩ hcongr]
    | .or h₁ h₂ =>
      dsimp only
      rw [evalHole_congr_on_compl D S g ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩ hcongr,
        evalHole_congr_on_compl D S g ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩ hcongr]
termination_by h.val

private lemma evalGate_of_evalHole {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) {α : V → Bool} (hg_true : D.evalGate α g = true)
    (h : Fin D.numGates) (hhole : evalHole D S g α h = true) :
    D.evalGate α h = true := by
  classical
  rw [evalHole] at hhole
  by_cases hgh : g = h
  · exact hgh ▸ hg_true
  · simp only [hgh, ↓reduceIte] at hhole
    match hgate : D.gates h with
    | .const b => rw [hgate] at hhole; exact (D.evalGate_const hgate).trans hhole
    | .lit v pos =>
      rw [hgate] at hhole; dsimp only at hhole
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte] at hhole; cases hhole
      · simp only [hv, ↓reduceIte] at hhole; rwa [D.evalGate_lit hgate]
    | .and h₁ h₂ =>
      rw [hgate] at hhole; dsimp only at hhole; rw [Bool.and_eq_true] at hhole
      rw [D.evalGate_and hgate, Bool.and_eq_true]
      exact ⟨evalGate_of_evalHole D S g hg_true ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩ hhole.1,
        evalGate_of_evalHole D S g hg_true ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩ hhole.2⟩
    | .or h₁ h₂ =>
      rw [hgate] at hhole; dsimp only at hhole; rw [Bool.or_eq_true] at hhole
      rw [D.evalGate_or hgate, Bool.or_eq_true]
      exact hhole.imp
        (evalGate_of_evalHole D S g hg_true ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩)
        (evalGate_of_evalHole D S g hg_true ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩)
termination_by h.val

private lemma evalHole_eq_true_of_disjoint {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) {α : V → Bool} (h : Fin D.numGates)
    (hdisj : Disjoint (D.subcircuitVars h) S) (heval : D.evalGate α h = true) :
    evalHole D S g α h = true := by
  classical
  rw [evalHole]
  split_ifs with hgh
  · rfl
  · match hgate : D.gates h with
    | .const b => rwa [D.evalGate_const hgate] at heval
    | .lit v pos =>
      have hv_not : v ∉ S :=
        Set.disjoint_left.mp hdisj (by rw [D.subcircuitVars_lit hgate]; exact rfl)
      rw [D.evalGate_lit hgate] at heval; dsimp only; simp only [hv_not, ↓reduceIte]; exact heval
    | .and h₁ h₂ =>
      rw [D.evalGate_and hgate, Bool.and_eq_true] at heval
      have hs := D.subcircuitVars_and hgate
      dsimp only; rw [Bool.and_eq_true]
      exact ⟨evalHole_eq_true_of_disjoint D S g ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩
          (hdisj.mono_left (hs ▸ Set.subset_union_left)) heval.1,
        evalHole_eq_true_of_disjoint D S g ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩
          (hdisj.mono_left (hs ▸ Set.subset_union_right)) heval.2⟩
    | .or h₁ h₂ =>
      rw [D.evalGate_or hgate, Bool.or_eq_true] at heval
      have hs := D.subcircuitVars_or hgate
      dsimp only; rw [Bool.or_eq_true]
      exact heval.imp
        (evalHole_eq_true_of_disjoint D S g ⟨h₁.1, Nat.lt_trans h₁.2 h.2⟩
          (hdisj.mono_left (hs ▸ Set.subset_union_left)))
        (evalHole_eq_true_of_disjoint D S g ⟨h₂.1, Nat.lt_trans h₂.2 h.2⟩
          (hdisj.mono_left (hs ▸ Set.subset_union_right)))
termination_by h.val

private lemma evalHole_gate_step {V : Type*} (D : NNFCircuit V) (S : Set V)
    (g : Fin D.numGates) (α : V → Bool) {h : Fin D.numGates} (hlt : g.val < h.val) :
    (∀ g₁ g₂, D.gates h = .or g₁ g₂ →
      (evalHole D S g α ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ = true ∨
       evalHole D S g α ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩ = true) →
      evalHole D S g α h = true) ∧
    (∀ g₁ g₂, D.gates h = .and g₁ g₂ →
      evalHole D S g α ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ = true →
      evalHole D S g α ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩ = true →
      evalHole D S g α h = true) := by
  have hne : g ≠ h := fun heq ↦ by omega
  constructor
  · intro g₁ g₂ hgate hor
    rw [evalHole]; simp only [hne, ↓reduceIte, hgate]
    simpa [Bool.or_eq_true] using hor
  · intro g₁ g₂ hgate h1 h2
    rw [evalHole]; simp only [hne, ↓reduceIte, hgate]
    simpa [Bool.and_eq_true] using And.intro h1 h2

private noncomputable def sdnnfAndRect {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (h g : Fin D.numGates) (β : V → Bool) : Bool :=
  let bit : Bool := if (lam h).1 ++ [false] <+: (lam g).1 then false else true
  D.evalGate β g && evalHole D (τ.posVars ((lam h).1 ++ [bit])) g β D.output

private noncomputable def sdnnfCandRect {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    Unit ⊕ Fin D.numGates ⊕ (Fin D.numGates × Bool) → (V → Bool) → Bool
  | .inl () => D.eval
  | .inr (.inl g) => fun β ↦
    D.evalGate β g && evalHole D (τ.posVars (lam g).1) g β D.output
  | .inr (.inr (h, b)) => fun β ↦
    match D.gates h with
    | .and g₁ g₂ =>
      let g : Fin D.numGates :=
        if b then ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩ else ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩
      sdnnfAndRect D τ lam h g β
    | _ => false

private lemma sdnnfCandRect_sound {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (idx : Unit ⊕ Fin D.numGates ⊕ (Fin D.numGates × Bool)) (β : V → Bool)
    (h : sdnnfCandRect D τ lam idx β = true) : D.eval β = true := by
  rcases idx with _ | g | ⟨hgate, b⟩
  · exact h
  · dsimp only [sdnnfCandRect] at h
    rw [Bool.and_eq_true] at h
    exact D.eval_def β ▸ evalGate_of_evalHole D _ g h.1 D.output h.2
  · dsimp only [sdnnfCandRect] at h
    cases hg : D.gates hgate with
    | const _ => simp [hg] at h
    | lit _ _ => simp [hg] at h
    | or _ _ => simp [hg] at h
    | and g₁ g₂ =>
      simp only [hg, sdnnfAndRect, Bool.and_eq_true] at h
      exact D.eval_def β ▸ evalGate_of_evalHole D _ _ h.1 D.output h.2

private noncomputable def activeCandFinset {V I : Type*} [Fintype I]
    (cand : I → (V → Bool) → Bool) (covered : Set (V → Bool)) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ β, β ∉ covered ∧ cand i β = true)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_activeCandFinset {V I : Type*} [Fintype I]
    {cand : I → (V → Bool) → Bool} {covered : Set (V → Bool)} {i : I} :
    i ∈ activeCandFinset cand covered ↔ ∃ β, β ∉ covered ∧ cand i β = true := by
  unfold activeCandFinset
  exact (@Finset.mem_filter I _ (fun _ ↦ Classical.propDecidable _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

private lemma card_activeCandFinset_le {V I : Type*} [Fintype I]
    (cand : I → (V → Bool) → Bool) (covered : Set (V → Bool)) :
    (activeCandFinset cand covered).card ≤ Fintype.card I := by
  unfold activeCandFinset
  exact (Finset.card_le_card (@Finset.filter_subset I _
    (fun _ ↦ Classical.propDecidable _) Finset.univ)).trans (by simp)

private lemma charlotteCanCoverIn_of_finite_cand {V : Type*} [Fintype V] {I : Type*} [Fintype I]
    {f : (V → Bool) → Bool} (τ : Vtree V) (hτ : τ.IsFullOver) (cand : I → (V → Bool) → Bool)
    (hsound : ∀ i β, cand i β = true → f β = true)
    (hcover : ∀ α, f α = true → ∀ p ∈ τ.ValidPos,
      ∃ i : I, IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (cand i) ∧ cand i α = true) :
    ∀ (m : ℕ) (covered : Set (V → Bool)),
      (activeCandFinset cand covered).card ≤ m → CharlotteCanCoverIn f covered m := by
  intro m; induction m with
  | zero =>
    intro covered hm α hα; by_contra hnc
    obtain ⟨i, _, hiα⟩ := hcover α hα [] τ.nil_mem_validPos
    have := Finset.card_pos.mpr ⟨i, mem_activeCandFinset.mpr ⟨α, hnc, hiα⟩⟩; omega
  | succ m ih =>
    intro covered hm; classical
    by_cases hall : ∀ α, f α = true → α ∈ covered
    · exact .inl hall
    · push Not at hall; obtain ⟨α, hα, hnc⟩ := hall
      refine .inr ⟨α, τ, hα, hnc, hτ, fun p hp ↦ ?_⟩
      obtain ⟨i, hrect, hiα⟩ := hcover α hα p hp
      refine ⟨cand i, hrect, hiα, hsound i, ih _ ?_⟩
      have hlt : (activeCandFinset cand (covered ∪ {β | cand i β = true})).card <
          (activeCandFinset cand covered).card := Finset.card_lt_card
        (Finset.ssubset_iff_of_subset
          (fun j hj ↦ by
            rw [mem_activeCandFinset] at hj ⊢
            exact let ⟨β, hnot, hbj⟩ := hj; ⟨β, fun hc ↦ hnot (.inl hc), hbj⟩) |>.mpr
          ⟨i, mem_activeCandFinset.mpr ⟨α, hnc, hiα⟩,
            by rw [mem_activeCandFinset]; exact fun ⟨_, hnot, hbi⟩ ↦ hnot (.inr hbi)⟩)
      omega

private lemma prefix_append_false_not_true {p q : List Bool}
    (h1 : p ++ [false] <+: q) (h2 : p ++ [true] <+: q) : False := by
  obtain ⟨r₁, hr₁⟩ := h1; obtain ⟨r₂, hr₂⟩ := h2
  have heq : p ++ ([false] ++ r₁) = p ++ ([true] ++ r₂) := by
    simpa only [List.append_assoc] using hr₁.trans hr₂.symm
  cases List.append_cancel_left heq

private lemma eval_isRectangle_of_not_strict_prefix {V : Type*} (D : NNFCircuit V)
    {τ : Vtree V} (hτ : τ.IsValid) {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hstr : D.IsStructuredBy τ lam) {p : List Bool} (hp : p ∈ τ.ValidPos)
    (hpre : ¬ ((lam D.output).1 <+: p ∧ (lam D.output).1 ≠ p)) :
    IsRectangle (τ.posVars p) (τ.posVars p)ᶜ D.eval := by
  by_cases hpre' : p <+: (lam D.output).1
  · exact IsRectangle.of_depends_left (τ.posVars p)ᶜ fun _ _ hcongr ↦
      D.evalGate_congr_on_subcircuitVars D.output fun v hv ↦
        hcongr v (Vtree.posVars_subset_of_prefix hpre' (hstr.1 D.output hv))
  · have hnp : ¬ (lam D.output).1 <+: p := fun h ↦
      hpre ⟨h, fun heq ↦ hpre' (heq ▸ List.prefix_rfl)⟩
    have hdisj := disjoint_posVars_of_incomparable hτ (lam D.output).2 hp hnp hpre'
    exact IsRectangle.of_depends_right (τ.posVars p) fun _ _ hcongr ↦
      D.evalGate_congr_on_subcircuitVars D.output fun v hv ↦
        hcongr v (Set.disjoint_left.mp hdisj (hstr.1 D.output hv))

private lemma sdnnf_and_leaf_rect {V : Type*} (D : NNFCircuit V) {τ : Vtree V} (hτ : τ.IsValid)
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}} (hstr : D.IsStructuredBy τ lam)
    {h g_s : Fin D.numGates} {b₀ : Bool} {p : List Bool} (hp : p ∈ τ.ValidPos)
    (hb₀_pre : (lam h).1 ++ [b₀] <+: p)
    (hs_strict : ¬ ((lam g_s).1 <+: p ∧ (lam g_s).1 ≠ p)) :
    IsRectangle (τ.posVars p) (τ.posVars p)ᶜ
      (fun β ↦ D.evalGate β g_s && evalHole D (τ.posVars ((lam h).1 ++ [b₀])) g_s β D.output) := by
  have hcompl : ∀ β₁ β₂, (∀ v ∈ (τ.posVars p)ᶜ, β₁ v = β₂ v) →
      evalHole D (τ.posVars ((lam h).1 ++ [b₀])) g_s β₁ D.output =
      evalHole D (τ.posVars ((lam h).1 ++ [b₀])) g_s β₂ D.output :=
    fun _ _ hcongr ↦ evalHole_congr_on_compl D _ g_s D.output fun v hv ↦
      hcongr v fun hvp ↦ hv (Vtree.posVars_subset_of_prefix hb₀_pre hvp)
  by_cases hpre' : p <+: (lam g_s).1
  · exact IsRectangle.of_conj
      (fun _ _ hcongr ↦ D.evalGate_congr_on_subcircuitVars g_s fun v hv ↦
        hcongr v (Vtree.posVars_subset_of_prefix hpre' (hstr.1 g_s hv))) hcompl
  · have hnp : ¬ (lam g_s).1 <+: p := fun hle ↦
      hs_strict ⟨hle, fun heq ↦ hpre' (heq ▸ List.prefix_rfl)⟩
    have hdisj := disjoint_posVars_of_incomparable hτ (lam g_s).2 hp hnp hpre'
    refine IsRectangle.of_depends_right (τ.posVars p) fun β₁ β₂ hcongr ↦ ?_
    have h1 : D.evalGate β₁ g_s = D.evalGate β₂ g_s :=
      D.evalGate_congr_on_subcircuitVars g_s fun v hv ↦
        hcongr v (Set.disjoint_left.mp hdisj (hstr.1 g_s hv))
    rw [h1, hcompl β₁ β₂ hcongr]

private lemma exists_sdnnfCandRect_of_eval {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (hτ : τ.IsValid) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hstr : D.IsStructuredBy τ lam) (α : V → Bool) (hα : D.eval α = true)
    (p : List Bool) (hp : p ∈ τ.ValidPos) :
    ∃ idx : Unit ⊕ Fin D.numGates ⊕ (Fin D.numGates × Bool),
      IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (sdnnfCandRect D τ lam idx) ∧
      sdnnfCandRect D τ lam idx α = true := by
  by_cases hpre : (lam D.output).1 <+: p ∧ (lam D.output).1 ≠ p
  · have hwalk : ∀ (k : ℕ) (h : Fin D.numGates), h.val = k →
        (lam h).1 <+: p → (lam h).1 ≠ p → D.evalGate α h = true →
        (∀ (S : Set V) (g : Fin D.numGates),
          g.val ≤ h.val → S ⊆ τ.posVars (lam h).1 →
          evalHole D S g α h = true → evalHole D S g α D.output = true) →
        ∃ idx : Fin D.numGates ⊕ (Fin D.numGates × Bool),
          IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (sdnnfCandRect D τ lam (.inr idx)) ∧
          sdnnfCandRect D τ lam (.inr idx) α = true := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro h hk hhp hne heval hctx
        cases hg : D.gates h with
        | const b =>
          have hb : b = true := by rw [D.evalGate_const hg] at heval; exact heval
          refine ⟨.inl h, IsRectangle.of_depends_right (τ.posVars p) fun β₁ β₂ hcongr ↦ ?_, ?_⟩
          · dsimp only [sdnnfCandRect]
            rw [D.evalGate_const hg, D.evalGate_const hg, hb, Bool.true_and, Bool.true_and]
            exact evalHole_congr_on_compl D _ h D.output fun v hv ↦
              hcongr v fun hvp ↦ hv (Vtree.posVars_subset_of_prefix hhp hvp)
          · dsimp only [sdnnfCandRect]; rw [heval, Bool.true_and]
            exact hctx (τ.posVars (lam h).1) h le_rfl Set.Subset.rfl (evalHole_self D _ h α)
        | lit v pos =>
          refine ⟨.inl h, ?_, ?_⟩
          · dsimp only [sdnnfCandRect]
            by_cases hv : v ∈ τ.posVars p
            · exact IsRectangle.of_conj
                (fun _ _ hcongr ↦ D.evalGate_congr_on_subcircuitVars h fun w hw ↦
                  hcongr w (by rw [D.subcircuitVars_lit hg] at hw; exact hw ▸ hv))
                (fun _ _ hcongr ↦ evalHole_congr_on_compl D _ h D.output fun w hw ↦
                  hcongr w fun hwp ↦ hw (Vtree.posVars_subset_of_prefix hhp hwp))
            · refine IsRectangle.of_depends_right (τ.posVars p) fun β₁ β₂ hcongr ↦ ?_
              rw [D.evalGate_congr_on_subcircuitVars h fun w hw ↦
                  hcongr w (by rw [D.subcircuitVars_lit hg] at hw; exact hw ▸ hv),
                evalHole_congr_on_compl D _ h D.output fun w hw ↦
                  hcongr w fun hwp ↦ hw (Vtree.posVars_subset_of_prefix hhp hwp)]
          · dsimp only [sdnnfCandRect]; rw [heval, Bool.true_and]
            exact hctx (τ.posVars (lam h).1) h le_rfl Set.Subset.rfl (evalHole_self D _ h α)
        | or g₁ g₂ =>
          let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩
          let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩
          obtain ⟨heq₁, heq₂⟩ := hstr.2.1 h g₁ g₂ hg
          rw [D.evalGate_or hg, Bool.or_eq_true] at heval
          rcases heval with h1 | h2
          · refine ih g₁.1 (hk ▸ g₁.2) g₁' rfl (heq₁ ▸ hhp) (heq₁ ▸ hne) h1 fun S g₀ hg₀ hS hh ↦ ?_
            exact hctx S g₀ (hg₀.trans (Nat.le_of_lt g₁.2)) (heq₁ ▸ hS)
              ((evalHole_gate_step D S g₀ α (Nat.lt_of_le_of_lt hg₀ g₁.2)).1 g₁ g₂ hg (.inl hh))
          · refine ih g₂.1 (hk ▸ g₂.2) g₂' rfl (heq₂ ▸ hhp) (heq₂ ▸ hne) h2 fun S g₀ hg₀ hS hh ↦ ?_
            exact hctx S g₀ (hg₀.trans (Nat.le_of_lt g₂.2)) (heq₂ ▸ hS)
              ((evalHole_gate_step D S g₀ α (Nat.lt_of_le_of_lt hg₀ g₂.2)).1 g₁ g₂ hg (.inr hh))
        | and g₁ g₂ =>
          let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩
          let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩
          rw [D.evalGate_and hg, Bool.and_eq_true] at heval
          obtain ⟨hint, hdir⟩ := hstr.2.2 h g₁ g₂ hg
          obtain ⟨r, hr⟩ := hhp
          cases r with
          | nil => exact (hne (by simpa using hr)).elim
          | cons b₀ rest =>
            have hb₀_pre : (lam h).1 ++ [b₀] <+: p := ⟨rest, by simpa using hr⟩
            have step_child : ∀ (bflag : Bool) (g_s g_o : Fin D.numGates),
                g_s = (if bflag then g₁' else g₂') → g_o = (if bflag then g₂' else g₁') →
                g_s.val < h.val → (lam h).1 ++ [b₀] <+: (lam g_s).1 →
                (lam h).1 ++ [!b₀] <+: (lam g_o).1 →
                D.evalGate α g_s = true → D.evalGate α g_o = true →
                ∃ idx : Fin D.numGates ⊕ (Fin D.numGates × Bool),
                  IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (sdnnfCandRect D τ lam (.inr idx)) ∧
                  sdnnfCandRect D τ lam (.inr idx) α = true := by
              intro bflag g_s g_o hgs_eq hgo_eq hlt_s hs_pre ho_pre hs_ev ho_ev
              have hdisj_so : Disjoint (D.subcircuitVars g_o) (τ.posVars ((lam h).1 ++ [b₀])) := by
                have hfork : Disjoint (τ.posVars ((lam h).1 ++ [b₀])) (τ.posVars (lam g_o).1) := by
                  cases b₀
                  · exact Vtree.disjoint_posVars_of_fork hτ hint List.prefix_rfl ho_pre
                  · exact (Vtree.disjoint_posVars_of_fork hτ hint ho_pre List.prefix_rfl).symm
                exact hfork.symm.mono_left (hstr.1 g_o)
              have hstep_ctx : ∀ (S : Set V) (g₀ : Fin D.numGates),
                  g₀.val ≤ g_s.val → S ⊆ τ.posVars ((lam h).1 ++ [b₀]) →
                  evalHole D S g₀ α g_s = true → evalHole D S g₀ α D.output = true := by
                intro S g₀ hg₀ hS_sub hhole
                refine hctx S g₀ (hg₀.trans (Nat.le_of_lt hlt_s))
                  (hS_sub.trans (Vtree.posVars_subset_of_prefix (List.prefix_append _ _))) ?_
                have hlt₀ : g₀.val < h.val := Nat.lt_of_le_of_lt hg₀ hlt_s
                have ho_hole :=
                  evalHole_eq_true_of_disjoint D S g₀ g_o (hdisj_so.mono_right hS_sub) ho_ev
                cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hgs_eq hgo_eq <;>
                  subst hgs_eq <;> subst hgo_eq
                · exact (evalHole_gate_step D S g₀ α hlt₀).2 g₁ g₂ hg ho_hole hhole
                · exact (evalHole_gate_step D S g₀ α hlt₀).2 g₁ g₂ hg hhole ho_hole
              by_cases hs_strict : (lam g_s).1 <+: p ∧ (lam g_s).1 ≠ p
              · exact ih g_s.val (hk ▸ hlt_s) g_s rfl hs_strict.1 hs_strict.2 hs_ev
                  fun S g₀ hg₀ hS hh ↦
                    hstep_ctx S g₀ hg₀ (hS.trans (Vtree.posVars_subset_of_prefix hs_pre)) hh
              · have hcand_eq : sdnnfCandRect D τ lam (.inr (.inr (h, bflag))) =
                    fun β ↦ D.evalGate β g_s &&
                      evalHole D (τ.posVars ((lam h).1 ++ [b₀])) g_s β D.output := by
                  funext β
                  dsimp only [sdnnfCandRect]; rw [hg]
                  change sdnnfAndRect D τ lam h (if bflag then g₁' else g₂') β = _
                  rw [← hgs_eq]; dsimp only [sdnnfAndRect]
                  have hbit : (if (lam h).1 ++ [false] <+: (lam g_s).1 then false else true) =
                      b₀ := by
                    cases b₀
                    · simp only [hs_pre, ↓reduceIte]
                    · simp only [show ¬ (lam h).1 ++ [false] <+: (lam g_s).1 from
                        fun hf ↦ prefix_append_false_not_true hf hs_pre, ↓reduceIte]
                  rw [hbit]
                refine ⟨.inr (h, bflag), ?_, ?_⟩
                · rw [hcand_eq]; exact sdnnf_and_leaf_rect D hτ hstr hp hb₀_pre hs_strict
                · rw [congrFun hcand_eq α, hs_ev, Bool.true_and]
                  exact hstep_ctx _ g_s le_rfl Set.Subset.rfl (evalHole_self D _ g_s α)
            cases b₀ <;> rcases hdir with ⟨h1f, h2t⟩ | ⟨h1t, h2f⟩
            · exact step_child true g₁' g₂' (by simp) (by simp) g₁.2 h1f h2t heval.1 heval.2
            · exact step_child false g₂' g₁' (by simp) (by simp) g₂.2 h2f h1t heval.2 heval.1
            · exact step_child false g₂' g₁' (by simp) (by simp) g₂.2 h2t h1f heval.2 heval.1
            · exact step_child true g₁' g₂' (by simp) (by simp) g₁.2 h1t h2f heval.1 heval.2
    obtain ⟨idx, hrect, hr⟩ := hwalk D.output.val D.output rfl hpre.1 hpre.2 (D.eval_def α ▸ hα)
      fun _ _ _ _ hh ↦ hh
    exact ⟨.inr idx, hrect, hr⟩
  · exact ⟨.inl (), eval_isRectangle_of_not_strict_prefix D hτ hstr hp hpre, hα⟩

/-- Repaired upper bound on the adversarial rectangle-cover number from any SDNNF circuit:
`adversarialCoverNum f ≤ 3 * D.numGates + 1`. -/
theorem adversarialCoverNum_le_three_mul_numGates_add_one {V : Type*} [Fintype V]
    {f : (V → Bool) → Bool} (D : NNFCircuit V) (τ : Vtree V) (hτ : τ.IsValid)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hstr : D.IsStructuredBy τ lam) (heval : ∀ α, D.eval α = f α) :
    adversarialCoverNum f ≤ 3 * D.numGates + 1 := by
  obtain ⟨τ', lam', hfull', hstr'⟩ := exists_full_vtree_extension_structured D hτ hstr
  have hcov : CharlotteCanCoverIn f ∅ (3 * D.numGates + 1) := by
    refine charlotteCanCoverIn_of_finite_cand τ' hfull' (sdnnfCandRect D τ' lam')
      (fun i β h ↦ (heval β).symm ▸ sdnnfCandRect_sound D τ' lam' i β h)
      (fun α hα p hp ↦ exists_sdnnfCandRect_of_eval D τ' hfull'.1 lam' hstr' α
        ((heval α).trans hα) p hp)
      (3 * D.numGates + 1) ∅ ?_
    refine (card_activeCandFinset_le _ _).trans ?_
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool]
    omega
  exact adversarialCoverNum_le hcov

private noncomputable def completeCandRect {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}) :
    Unit ⊕ Fin D.numGates → (V → Bool) → Bool
  | .inl () => D.eval
  | .inr g => fun β ↦ D.evalGate β g && evalHole D (τ.posVars (lam g).1) g β D.output

private lemma completeCandRect_sound {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (idx : Unit ⊕ Fin D.numGates) (β : V → Bool)
    (h : completeCandRect D τ lam idx β = true) : D.eval β = true := by
  rcases idx with _ | g
  · exact h
  · dsimp only [completeCandRect] at h
    rw [Bool.and_eq_true] at h
    exact D.eval_def β ▸ evalGate_of_evalHole D _ g h.1 D.output h.2

private lemma exists_completeCandRect_of_eval {V : Type*} (D : NNFCircuit V) (τ : Vtree V)
    (hτ : τ.IsValid) (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hcomp : D.IsCompleteStructuredBy τ lam) (α : V → Bool) (hα : D.eval α = true)
    (p : List Bool) (hp : p ∈ τ.ValidPos) :
    ∃ idx : Unit ⊕ Fin D.numGates,
      IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (completeCandRect D τ lam idx) ∧
      completeCandRect D τ lam idx α = true := by
  have hstr := hcomp.isStructuredBy
  by_cases hpre : (lam D.output).1 <+: p ∧ (lam D.output).1 ≠ p
  · have hwalk : ∀ (k : ℕ) (h : Fin D.numGates), h.val = k →
        (lam h).1 <+: p → (lam h).1 ≠ p → D.evalGate α h = true →
        (∀ (S : Set V) (g : Fin D.numGates),
          g.val ≤ h.val → S ⊆ τ.posVars (lam h).1 →
          evalHole D S g α h = true → evalHole D S g α D.output = true) →
        ∃ g : Fin D.numGates,
          IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (completeCandRect D τ lam (.inr g)) ∧
          completeCandRect D τ lam (.inr g) α = true := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro h hk hhp hne heval hctx
        cases hg : D.gates h with
        | const b =>
          have hb : b = true := by rw [D.evalGate_const hg] at heval; exact heval
          refine ⟨h, IsRectangle.of_depends_right (τ.posVars p) fun β₁ β₂ hcongr ↦ ?_, ?_⟩
          · dsimp only [completeCandRect]
            rw [D.evalGate_const hg, D.evalGate_const hg, hb, Bool.true_and, Bool.true_and]
            exact evalHole_congr_on_compl D _ h D.output fun v hv ↦
              hcongr v fun hvp ↦ hv (Vtree.posVars_subset_of_prefix hhp hvp)
          · dsimp only [completeCandRect]; rw [heval, Bool.true_and]
            exact hctx (τ.posVars (lam h).1) h le_rfl Set.Subset.rfl (evalHole_self D _ h α)
        | lit v pos =>
          obtain ⟨r, hr⟩ := hhp
          cases r with
          | nil => exact (hne (by simpa using hr)).elim
          | cons b rest =>
            have hvld := (Vtree.mem_validPos_iff).mp hp
            rw [← hr, Vtree.subtreeAt_append, hcomp.1 h v pos hg] at hvld; simp at hvld
        | or g₁ g₂ =>
          let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩
          let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩
          obtain ⟨heq₁, heq₂⟩ := hcomp.2.1 h g₁ g₂ hg
          rw [D.evalGate_or hg, Bool.or_eq_true] at heval
          rcases heval with h1 | h2
          · refine ih g₁.1 (hk ▸ g₁.2) g₁' rfl (heq₁ ▸ hhp) (heq₁ ▸ hne) h1 fun S g₀ hg₀ hS hh ↦ ?_
            exact hctx S g₀ (hg₀.trans (Nat.le_of_lt g₁.2)) (heq₁ ▸ hS)
              ((evalHole_gate_step D S g₀ α (Nat.lt_of_le_of_lt hg₀ g₁.2)).1 g₁ g₂ hg (.inl hh))
          · refine ih g₂.1 (hk ▸ g₂.2) g₂' rfl (heq₂ ▸ hhp) (heq₂ ▸ hne) h2 fun S g₀ hg₀ hS hh ↦ ?_
            exact hctx S g₀ (hg₀.trans (Nat.le_of_lt g₂.2)) (heq₂ ▸ hS)
              ((evalHole_gate_step D S g₀ α (Nat.lt_of_le_of_lt hg₀ g₂.2)).1 g₁ g₂ hg (.inr hh))
        | and g₁ g₂ =>
          let g₁' : Fin D.numGates := ⟨g₁.1, Nat.lt_trans g₁.2 h.2⟩
          let g₂' : Fin D.numGates := ⟨g₂.1, Nat.lt_trans g₂.2 h.2⟩
          rw [D.evalGate_and hg, Bool.and_eq_true] at heval
          obtain ⟨hint, hdir⟩ := hcomp.2.2 h g₁ g₂ hg
          obtain ⟨r, hr⟩ := hhp
          cases r with
          | nil => exact (hne (by simpa using hr)).elim
          | cons b₀ rest =>
            have hb₀_pre : (lam h).1 ++ [b₀] <+: p := ⟨rest, by simpa using hr⟩
            have step_child : ∀ (bflag : Bool) (g_s g_o : Fin D.numGates),
                g_s = (if bflag then g₁' else g₂') → g_o = (if bflag then g₂' else g₁') →
                g_s.val < h.val → (lam g_s).1 = (lam h).1 ++ [b₀] →
                (lam g_o).1 = (lam h).1 ++ [!b₀] →
                D.evalGate α g_s = true → D.evalGate α g_o = true →
                ∃ g : Fin D.numGates,
                  IsRectangle (τ.posVars p) (τ.posVars p)ᶜ (completeCandRect D τ lam (.inr g)) ∧
                  completeCandRect D τ lam (.inr g) α = true := by
              intro bflag g_s g_o hgs_eq hgo_eq hlt_s hs_eq ho_eq hs_ev ho_ev
              have hdisj_so : Disjoint (D.subcircuitVars g_o) (τ.posVars (lam g_s).1) := by
                have hfork : Disjoint (τ.posVars (lam g_s).1) (τ.posVars (lam g_o).1) := by
                  rw [hs_eq, ho_eq]; cases b₀
                  · exact Vtree.disjoint_posVars_of_fork hτ hint List.prefix_rfl List.prefix_rfl
                  · exact (Vtree.disjoint_posVars_of_fork hτ hint List.prefix_rfl
                      List.prefix_rfl).symm
                exact hfork.symm.mono_left (hstr.1 g_o)
              have hstep_ctx : ∀ (S : Set V) (g₀ : Fin D.numGates),
                  g₀.val ≤ g_s.val → S ⊆ τ.posVars (lam g_s).1 →
                  evalHole D S g₀ α g_s = true → evalHole D S g₀ α D.output = true := by
                intro S g₀ hg₀ hS_sub hhole
                refine hctx S g₀ (hg₀.trans (Nat.le_of_lt hlt_s))
                  (hS_sub.trans (Vtree.posVars_subset_of_prefix (hs_eq ▸ List.prefix_append _ _)))
                  ?_
                have hlt₀ : g₀.val < h.val := Nat.lt_of_le_of_lt hg₀ hlt_s
                have ho_hole :=
                  evalHole_eq_true_of_disjoint D S g₀ g_o (hdisj_so.mono_right hS_sub) ho_ev
                cases bflag <;> simp only [Bool.false_eq_true, ↓reduceIte] at hgs_eq hgo_eq <;>
                  subst hgs_eq <;> subst hgo_eq
                · exact (evalHole_gate_step D S g₀ α hlt₀).2 g₁ g₂ hg ho_hole hhole
                · exact (evalHole_gate_step D S g₀ α hlt₀).2 g₁ g₂ hg hhole ho_hole
              by_cases hseq : (lam g_s).1 = p
              · refine ⟨g_s, IsRectangle.of_conj
                  (fun _ _ hc ↦ D.evalGate_congr_on_subcircuitVars g_s fun v hv ↦
                    hc v (hseq ▸ hstr.1 g_s hv))
                  (fun _ _ hc ↦ evalHole_congr_on_compl D _ g_s D.output fun v hv ↦
                    hc v (hseq ▸ hv)), ?_⟩
                dsimp only [completeCandRect]; rw [hs_ev, Bool.true_and]
                exact hstep_ctx _ g_s le_rfl Set.Subset.rfl (evalHole_self D _ g_s α)
              · exact ih g_s.val (hk ▸ hlt_s) g_s rfl (hs_eq.symm ▸ hb₀_pre) hseq hs_ev hstep_ctx
            cases b₀ <;> rcases hdir with ⟨h1f, h2t⟩ | ⟨h1t, h2f⟩
            · exact step_child true g₁' g₂' (by simp) (by simp) g₁.2 h1f h2t heval.1 heval.2
            · exact step_child false g₂' g₁' (by simp) (by simp) g₂.2 h2f h1t heval.2 heval.1
            · exact step_child false g₂' g₁' (by simp) (by simp) g₂.2 h2t h1f heval.2 heval.1
            · exact step_child true g₁' g₂' (by simp) (by simp) g₁.2 h1t h2f heval.1 heval.2
    obtain ⟨g, hrect, hr⟩ := hwalk D.output.val D.output rfl hpre.1 hpre.2 (D.eval_def α ▸ hα)
      fun _ _ _ _ hh ↦ hh
    exact ⟨.inr g, hrect, hr⟩
  · exact ⟨.inl (), eval_isRectangle_of_not_strict_prefix D hτ hstr hp hpre, hα⟩

/-- Linear upper bound on the adversarial rectangle-cover number from any complete SDNNF circuit:
`adversarialCoverNum f ≤ D.numGates + 1`. -/
theorem adversarialCoverNum_le_numGates_add_one {V : Type*} [Fintype V]
    {f : (V → Bool) → Bool} (D : NNFCircuit V) (τ : Vtree V) (hτ : τ.IsValid)
    (lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos})
    (hcomp : D.IsCompleteStructuredBy τ lam) (heval : ∀ α, D.eval α = f α) :
    adversarialCoverNum f ≤ D.numGates + 1 := by
  obtain ⟨τ', lam', hfull', hcomp'⟩ := exists_full_vtree_extension_complete D hτ hcomp
  have hcov : CharlotteCanCoverIn f ∅ (D.numGates + 1) := by
    refine charlotteCanCoverIn_of_finite_cand τ' hfull' (completeCandRect D τ' lam')
      (fun i β h ↦ (heval β).symm ▸ completeCandRect_sound D τ' lam' i β h)
      (fun α hα p hp ↦ exists_completeCandRect_of_eval D τ' hfull'.1 lam' hcomp' α
        ((heval α).trans hα) p hp)
      (D.numGates + 1) ∅ ?_
    refine (card_activeCandFinset_le _ _).trans ?_
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    omega
  exact adversarialCoverNum_le hcov

end SDNNFUpperBound

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Two-variable parity function `x₀ ⊕ x₁` on `Fin 2`. -/
def xorBool2 (α : Fin 2 → Bool) : Bool :=
  xor (α 0) (α 1)

/-- Explicit 2-rectangle cover and exact adversarial cover number `R_a(\mathrm{XOR}_2) = 2`. -/
theorem adversarialCoverNum_xorBool2_witness :
    IsRectangleCover xorBool2
      {fun α ↦ α 0 && !(α 1), fun α ↦ !(α 0) && α 1} ∧
    adversarialCoverNum xorBool2 = 2 := by
  refine ⟨⟨Set.toFinite _, ?_, fun α ↦ ?_⟩, le_antisymm ?_ ?_⟩
  · rintro r (rfl | rfl)
    · exact ⟨{0}, {0}ᶜ, disjoint_compl_right, Set.union_compl_self _,
        IsRectangle.of_conj (fun _ _ h ↦ h 0 rfl) (fun _ _ h ↦ congrArg (!·) (h 1 (by decide)))⟩
    · exact ⟨{0}, {0}ᶜ, disjoint_compl_right, Set.union_compl_self _,
        IsRectangle.of_conj (fun _ _ h ↦ congrArg (!·) (h 0 rfl)) (fun _ _ h ↦ h 1 (by decide))⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      xorBool2]
    cases α 0 <;> cases α 1 <;> decide
  · refine adversarialCoverNum_le (charlotteCanCoverIn_of_card_le xorBool2 2 ∅ ?_)
    have heq : uncoveredFinset xorBool2 ∅ =
        Finset.univ.filter (fun α : Fin 2 → Bool ↦ xorBool2 α = true) := by
      ext α; simp [mem_uncoveredFinset]
    rw [heq]; decide
  · have hmodels : (Finset.univ.filter fun α : Fin 2 → Bool ↦ xorBool2 α = true).card = 2 := by
      decide
    have hle := card_models_le_adversarialCoverNum_mul xorBool2 1 fun _ τ _ hτ ↦ ?_
    · rw [hmodels, Nat.mul_one] at hle; exact hle
    · rcases τ with v | ⟨l, r⟩
      · have h0 := hτ.2 0; have h1 := hτ.2 1
        simp only [Vtree.vars_leaf, List.mem_singleton] at h0 h1
        exact absurd (h0.trans h1.symm) (by decide)
      · have hl_leaf : ∃ u : Fin 2, l = .leaf u := by
          rcases l with u | ⟨l₁, l₂⟩
          · exact ⟨u, rfl⟩
          · exfalso
            have hcard := Finset.card_le_card
              (Finset.subset_univ ((Vtree.node (Vtree.node l₁ l₂) r).vars.toFinset))
            rw [List.toFinset_card_of_nodup hτ.1] at hcard
            have pos_len : ∀ σ : Vtree (Fin 2), 1 ≤ σ.vars.length := fun σ ↦ by
              induction σ with
              | leaf _ => simp
              | node a _ iha _ => simp only [Vtree.vars_node, List.length_append]; omega
            have h1 := pos_len l₁; have h2 := pos_len l₂; have h3 := pos_len r
            simp only [Vtree.vars_node, List.length_append, Finset.card_univ,
              Fintype.card_fin] at hcard
            omega
        obtain ⟨u, rfl⟩ := hl_leaf
        refine ⟨[false], by simp [Vtree.mem_validPos_iff], fun rect hrect _ hsound ↦ ?_⟩
        have hpv : (Vtree.node (.leaf u) r).posVars [false] = {u} := by
          simp [Vtree.posVars_def, Vtree.varSet_def]
        rw [hpv] at hrect
        by_contra! hgt
        have heq_set : Finset.univ.filter (fun β ↦ rect β = true) =
            Finset.univ.filter (fun β ↦ xorBool2 β = true) :=
          Finset.eq_of_subset_of_card_le
            (fun β hβ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hsound β (Finset.mem_filter.mp hβ).2⟩) (by omega)
        let α₁ : Fin 2 → Bool := fun i ↦ i == 0
        let α₂ : Fin 2 → Bool := fun i ↦ i == 1
        have hmem1 : α₁ ∈ Finset.univ.filter (fun β ↦ xorBool2 β = true) := by decide
        have hmem2 : α₂ ∈ Finset.univ.filter (fun β ↦ xorBool2 β = true) := by decide
        rw [← heq_set] at hmem1 hmem2
        have hr1 : rect α₁ = true := (Finset.mem_filter.mp hmem1).2
        have hr2 : rect α₂ = true := (Finset.mem_filter.mp hmem2).2
        fin_cases u
        · let _ : DecidablePred (· ∈ ({0} : Set (Fin 2))) :=
            fun x ↦ inferInstanceAs (Decidable (x = 0))
          have hf_p := hsound _ (hrect.paste {0} hr1 hr2)
          have hfalse : xorBool2 (fun v ↦ if v ∈ ({0} : Set (Fin 2)) then α₁ v else α₂ v) =
              false := by decide
          rw [hfalse] at hf_p; cases hf_p
        · let _ : DecidablePred (· ∈ ({1} : Set (Fin 2))) :=
            fun x ↦ inferInstanceAs (Decidable (x = 1))
          have hf_p := hsound _ (hrect.paste {1} hr1 hr2)
          have hfalse : xorBool2 (fun v ↦ if v ∈ ({1} : Set (Fin 2)) then α₁ v else α₂ v) =
              false := by decide
          rw [hfalse] at hf_p; cases hf_p

end Witnesses

end Papers.arxiv_2502_00434
