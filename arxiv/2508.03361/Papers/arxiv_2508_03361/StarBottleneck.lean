module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.OnlineLower

/-!
# Generalized Stars, Bottleneck Walks, and Collision Stopping Times

Formalization of the star-graph bottleneck lemma, collision stopping times, inter-collision
birthday gaps, and deterministic bounds on non-centre exploration times in Baguley, Göbel,
Klodt, Skretas, Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `IsGenStarAt`, `IsGenStarFamily`, `starCentreOf`, `starCentres`: generalized star graphs
  (allowing isolated vertices) and families indexed by unique centres (`sec:bottleneck`).
- `temporalWalk_repeat_centre_of_genStar`, `temporalWalk_repeat_snapshot_of_genStarFamily`:
  any temporal walk between two distinct non-centres must repeat a centre/snapshot
  (`lem:pathsthroughC`).
- `HasRepeatIn`, `collisionTime`, `birthdayGap`: collision stopping times $t_i$ (`eq:t_i`) and
  inter-collision birthday gaps $\tau_{i+1} = t_{i+1} - t_i$.
- `visitTimeFrom_noncentres_ge`, `visitTime_noncentres_bounds`: exploration time of non-centres
  is sandwiched between $t_{|L|-1}$ and $t_{|L|}$ (`lem:leaves-exp`).

## Source correspondence

- Section 5.1 (`arXiv:2508.03361v1`, `main.tex` L1367–1415): `lem:pathsthroughC`, `eq:t_i`,
  `lem:leaves-exp`.
-/

public section

namespace Papers.arxiv_2508_03361

open SimpleGraph
open scoped BigOperators

/-! ### Generalized stars and `lem:pathsthroughC` -/

/-- A simple graph `F` on vertex set `V` is a *generalized star* with centre `c : V` if every
edge of `F` is incident to `c` (allowing isolated vertices as well as full stars). -/
def IsGenStarAt {V : Type*} (c : V) (F : SimpleGraph V) : Prop :=
  ∀ u v : V, F.Adj u v → u = c ∨ v = c

theorem isGenStarAt_def {V : Type*} (c : V) (F : SimpleGraph V) :
    IsGenStarAt c F = ∀ u v : V, F.Adj u v → u = c ∨ v = c := by
  rw [IsGenStarAt]

@[simp]
theorem isGenStarAt_iff {V : Type*} (c : V) (F : SimpleGraph V) :
    IsGenStarAt c F ↔ ∀ u v : V, F.Adj u v → u = c ∨ v = c := by
  rw [IsGenStarAt]

theorem isGenStarAt_starAt {V : Type*} (c : V) : IsGenStarAt c (starAt c) :=
  fun u v h ↦ ((starAt_adj c u v).mp h).2

/-- A family `S` of graphs on `V` is a *generalized star family* with centre set `K` and centre
assignment `centreOf : SimpleGraph V → V` if every `F ∈ S` has `centreOf F ∈ K` and is a
generalized star at `centreOf F`, and `centreOf` is injective on `S`. -/
def IsGenStarFamily {V : Type*} (S : Set (SimpleGraph V)) (K : Set V)
    (centreOf : SimpleGraph V → V) : Prop :=
  (∀ F ∈ S, centreOf F ∈ K ∧ IsGenStarAt (centreOf F) F) ∧
    Set.InjOn centreOf S

theorem isGenStarFamily_def {V : Type*} (S : Set (SimpleGraph V)) (K : Set V)
    (centreOf : SimpleGraph V → V) :
    IsGenStarFamily S K centreOf =
      ((∀ F ∈ S, centreOf F ∈ K ∧ IsGenStarAt (centreOf F) F) ∧ Set.InjOn centreOf S) := by
  rw [IsGenStarFamily]

@[simp]
theorem isGenStarFamily_iff {V : Type*} (S : Set (SimpleGraph V)) (K : Set V)
    (centreOf : SimpleGraph V → V) :
    IsGenStarFamily S K centreOf ↔
      (∀ F ∈ S, centreOf F ∈ K ∧ IsGenStarAt (centreOf F) F) ∧ Set.InjOn centreOf S := by
  rw [IsGenStarFamily]

/-- Canonical centre of a graph `F` on a nonempty vertex set `V` (returning `c` whenever
`F = starAt c` and `3 ≤ |V|`). -/
noncomputable def starCentreOf {V : Type*} [Nonempty V] (F : SimpleGraph V) : V := by
  classical
  exact if h : ∃ c : V, F = starAt c then Classical.choose h else Classical.arbitrary V

private theorem starCentreOf_starAt {V : Type*} [Fintype V] [Nonempty V]
    (hcard : 3 ≤ Fintype.card V) (c : V) :
    starCentreOf (starAt c) = c := by
  classical
  have hex : ∃ c' : V, starAt c = starAt c' := ⟨c, rfl⟩
  have hdef : starCentreOf (starAt c) = Classical.choose hex := by
    simp only [starCentreOf, hex, ↓reduceDIte]
  rw [hdef]
  exact starAt_injective hcard (Classical.choose_spec hex).symm

/-- Canonical Finset of centres of a finite set `S` of stars on `V`. -/
noncomputable def starCentres {V : Type*} [Fintype V] (S : Finset (SimpleGraph V)) : Finset V := by
  classical
  exact Finset.univ.filter fun c : V ↦ starAt c ∈ S

theorem mem_starCentres_iff {V : Type*} [Fintype V] (S : Finset (SimpleGraph V)) (c : V) :
    c ∈ starCentres S ↔ starAt c ∈ S := by
  classical
  simp [starCentres]

theorem image_starAt_starCentres {V : Type*} [Fintype V] [DecidableEq (SimpleGraph V)]
    {S : Finset (SimpleGraph V)} (hS : ∀ F ∈ S, ∃ c : V, F = starAt c) :
    (starCentres S).image starAt = S := by
  ext F
  simp only [Finset.mem_image, mem_starCentres_iff]
  exact ⟨fun ⟨c, hc, hEq⟩ ↦ hEq ▸ hc, fun hF ↦ let ⟨c, hc⟩ := hS F hF; ⟨c, hc ▸ hF, hc.symm⟩⟩

theorem card_starCentres {V : Type*} [Fintype V] (hcard : 3 ≤ Fintype.card V)
    {S : Finset (SimpleGraph V)} (hS : ∀ F ∈ S, ∃ c : V, F = starAt c) :
    (starCentres S).card = S.card := by
  classical
  conv_rhs => rw [← image_starAt_starCentres hS]
  exact (Finset.card_image_of_injective _ (starAt_injective hcard)).symm

theorem isGenStarFamily_stars {V : Type*} [Fintype V] [Nonempty V] (hcard : 3 ≤ Fintype.card V)
    {S : Finset (SimpleGraph V)} (hS : ∀ F ∈ S, ∃ c : V, F = starAt c) :
    IsGenStarFamily (S : Set (SimpleGraph V)) (starCentres S : Set V) starCentreOf := by
  refine ⟨fun F hF ↦ ?_, fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_⟩
  · rcases hS F (Finset.mem_coe.mp hF) with ⟨c, rfl⟩
    rw [starCentreOf_starAt hcard c]
    exact ⟨Finset.mem_coe.mpr ((mem_starCentres_iff S c).mpr (Finset.mem_coe.mp hF)),
      isGenStarAt_starAt c⟩
  · rcases hS F₁ (Finset.mem_coe.mp hF₁) with ⟨c₁, rfl⟩
    rcases hS F₂ (Finset.mem_coe.mp hF₂) with ⟨c₂, rfl⟩
    rw [starCentreOf_starAt hcard c₁, starCentreOf_starAt hcard c₂] at hEq
    rw [hEq]

/-- **Lemma `lem:pathsthroughC`** (`arXiv:2508.03361v1`, Section 5.1): in a temporal graph whose
snapshots are generalized stars with centres `centre t ∈ K`, any temporal walk between two
distinct non-centres `u, v ∈ Kᶜ` must repeat a centre at two distinct step indices. -/
theorem temporalWalk_repeat_centre_of_genStar {V : Type*} {G : TemporalGraph V}
    {K : Set V} {centre : ℕ → V}
    (hgen : ∀ t : ℕ, centre t ∈ K ∧ IsGenStarAt (centre t) (G t))
    {T : ℕ} {u v : V} (hu : u ∈ Kᶜ) (hv : v ∈ Kᶜ) (huv : u ≠ v)
    (w : TemporalWalk G T u v) :
    ∃ i j : Fin w.length, i < j ∧ centre (w.times i) = centre (w.times j) := by
  classical
  have hlen_pos : 0 < w.length := by
    by_contra h0
    have hlen0 : w.length = 0 := Nat.eq_zero_of_not_pos h0
    have hlast0 : (0 : Fin (w.length + 1)) = Fin.last w.length := by ext; simp [hlen0]
    exact huv (w.start_eq.symm.trans ((congrArg w.verts hlast0).trans w.end_eq))
  have hlen_ge2 : 2 ≤ w.length := by
    by_contra hlt2
    have hlen1 : w.length = 1 := by omega
    have hadj := w.adj ⟨0, hlen_pos⟩
    have h0 : (⟨0, hlen_pos⟩ : Fin w.length).castSucc = 0 := by ext; rfl
    have h1 : (⟨0, hlen_pos⟩ : Fin w.length).succ = Fin.last w.length := by ext; simp [hlen1]
    rw [h0, w.start_eq, h1, w.end_eq] at hadj
    rcases (hgen (w.times ⟨0, hlen_pos⟩)).2 u v hadj with huc | hvc
    · exact hu (huc ▸ (hgen _).1)
    · exact hv (hvc ▸ (hgen _).1)
  let midIdx : Fin (w.length - 1) → Fin (w.length + 1) := fun m ↦ ⟨m.1 + 1, by omega⟩
  have hex_mid : ∀ i : Fin w.length,
      ∃ m : Fin (w.length - 1), w.verts (midIdx m) = centre (w.times i) := by
    intro i
    rcases (hgen (w.times i)).2 _ _ (w.adj i) with hc1 | hc2
    · have hi0 : i.1 ≠ 0 := by
        intro h0
        have hic : i.castSucc = 0 := by ext; exact h0
        rw [hic, w.start_eq] at hc1
        exact hu (hc1 ▸ (hgen (w.times i)).1)
      refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      have hidx : midIdx ⟨i.1 - 1, by omega⟩ = i.castSucc := by
        ext; simp [midIdx]; omega
      rw [hidx, hc1]
    · have hilast : i.1 + 1 ≠ w.length := by
        intro hl
        have his : i.succ = Fin.last w.length := by ext; exact hl
        rw [his, w.end_eq] at hc2
        exact hv (hc2 ▸ (hgen (w.times i)).1)
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      have hidx : midIdx ⟨i.1, by omega⟩ = i.succ := by ext; rfl
      rw [hidx, hc2]
  let f : Fin w.length → Fin (w.length - 1) := fun i ↦ Classical.choose (hex_mid i)
  have hf_spec : ∀ i : Fin w.length, w.verts (midIdx (f i)) = centre (w.times i) :=
    fun i ↦ Classical.choose_spec (hex_mid i)
  have hcard_lt : Fintype.card (Fin (w.length - 1)) < Fintype.card (Fin w.length) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard_lt with ⟨i, j, hij, hfeq⟩
  have hceq : centre (w.times i) = centre (w.times j) := by
    rw [← hf_spec i, hfeq, hf_spec j]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, hceq⟩
  · exact ⟨j, i, hgt, hceq.symm⟩

/-- Snapshot-repetition form of **Lemma `lem:pathsthroughC`**: when every snapshot of `G` belongs
to a generalized star family `S` with centres in `K`, any temporal walk between two distinct
non-centres repeats a snapshot at two distinct step indices. -/
theorem temporalWalk_repeat_snapshot_of_genStarFamily {V : Type*} {G : TemporalGraph V}
    {S : Set (SimpleGraph V)} {K : Set V} {centreOf : SimpleGraph V → V}
    (hfam : IsGenStarFamily S K centreOf) (hG : ∀ t : ℕ, G t ∈ S)
    {T : ℕ} {u v : V} (hu : u ∈ Kᶜ) (hv : v ∈ Kᶜ) (huv : u ≠ v)
    (w : TemporalWalk G T u v) :
    ∃ i j : Fin w.length, i < j ∧ G (w.times i) = G (w.times j) := by
  rcases temporalWalk_repeat_centre_of_genStar (fun t ↦ hfam.1 (G t) (hG t)) hu hv huv w with
    ⟨i, j, hij, hceq⟩
  exact ⟨i, j, hij, hfam.2 (hG (w.times i)) (hG (w.times j)) hceq⟩

/-! ### Collision stopping times `t_i`, birthday gaps `τ_i`, and `lem:leaves-exp` -/

/-- `HasRepeatIn X a b` holds when the half-open index interval `[a, b)` contains two distinct
indices `a ≤ i < j < b` with `X i = X j`. -/
def HasRepeatIn {α : Type*} (X : ℕ → α) (a b : ℕ) : Prop :=
  ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j < b ∧ X i = X j

theorem hasRepeatIn_def {α : Type*} (X : ℕ → α) (a b : ℕ) :
    HasRepeatIn X a b = ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j < b ∧ X i = X j := by
  rw [HasRepeatIn]

@[simp]
theorem hasRepeatIn_iff {α : Type*} (X : ℕ → α) (a b : ℕ) :
    HasRepeatIn X a b ↔ ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j < b ∧ X i = X j := by
  rw [HasRepeatIn]

theorem HasRepeatIn.mono_right {α : Type*} {X : ℕ → α} {a b₁ b₂ : ℕ}
    (h : HasRepeatIn X a b₁) (hb : b₁ ≤ b₂) : HasRepeatIn X a b₂ :=
  let ⟨i, j, hai, hij, hjb, hEq⟩ := h
  ⟨i, j, hai, hij, lt_of_lt_of_le hjb hb, hEq⟩

theorem HasRepeatIn.mono_left {α : Type*} {X : ℕ → α} {a₁ a₂ b : ℕ}
    (ha : a₁ ≤ a₂) (h : HasRepeatIn X a₂ b) : HasRepeatIn X a₁ b :=
  let ⟨i, j, hai, hij, hjb, hEq⟩ := h
  ⟨i, j, le_trans ha hai, hij, hjb, hEq⟩

theorem HasRepeatIn.comp_injective {α β : Type*} {X : ℕ → α} {f : α → β}
    (hf : Function.Injective f) {a b : ℕ} :
    HasRepeatIn (f ∘ X) a b ↔ HasRepeatIn X a b := by
  simp only [hasRepeatIn_iff, Function.comp_apply]
  exact ⟨fun ⟨i, j, h1, h2, h3, h4⟩ ↦ ⟨i, j, h1, h2, h3, hf h4⟩,
         fun ⟨i, j, h1, h2, h3, h4⟩ ↦ ⟨i, j, h1, h2, h3, congrArg f h4⟩⟩

theorem hasRepeatIn_congr {α : Type*} {X₁ X₂ : ℕ → α} {a b : ℕ}
    (h : ∀ s < b, X₁ s = X₂ s) : HasRepeatIn X₁ a b ↔ HasRepeatIn X₂ a b := by
  simp only [hasRepeatIn_iff]
  constructor
  · rintro ⟨i, j, hai, hij, hjb, hEq⟩
    exact ⟨i, j, hai, hij, hjb, by rw [← h i (lt_trans hij hjb), ← h j hjb, hEq]⟩
  · rintro ⟨i, j, hai, hij, hjb, hEq⟩
    exact ⟨i, j, hai, hij, hjb, by rw [h i (lt_trans hij hjb), h j hjb, hEq]⟩

/-- By the pigeonhole principle, any interval of length `Fintype.card α + 1` in `X : ℕ → α`
contains a repeated element. -/
theorem hasRepeatIn_add_card_add_one {α : Type*} [Fintype α] (X : ℕ → α) (a : ℕ) :
    HasRepeatIn X a (a + Fintype.card α + 1) := by
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by
    simp only [Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (Fintype.card α + 1) ↦ X (a + r.1)) hlt
    with ⟨r₁, r₂, hne, hEq⟩
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact ⟨a + r₁.1, a + r₂.1, by omega, by omega, by omega, hEq⟩
  · exact ⟨a + r₂.1, a + r₁.1, by omega, by omega, by omega, hEq.symm⟩

/-- Collision stopping times $t_i$ (`eq:t_i`, `arXiv:2508.03361v1`, Section 5.1): $t_0 = 0$ and
$t_{i+1}$ is the smallest $t$ such that the interval $[t_i, t)$ contains two equal values of
`X`. -/
noncomputable def collisionTime {α : Type*} [Fintype α] (X : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    by
      classical
      exact Nat.find (⟨_, hasRepeatIn_add_card_add_one X (collisionTime X i)⟩ :
        ∃ t : ℕ, HasRepeatIn X (collisionTime X i) t)

@[simp]
theorem collisionTime_zero {α : Type*} [Fintype α] (X : ℕ → α) : collisionTime X 0 = 0 := by
  rw [collisionTime]

theorem hasRepeatIn_collisionTime_succ {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    HasRepeatIn X (collisionTime X i) (collisionTime X (i + 1)) := by
  classical
  rw [collisionTime]
  exact Nat.find_spec (⟨_, hasRepeatIn_add_card_add_one X (collisionTime X i)⟩ :
    ∃ t : ℕ, HasRepeatIn X (collisionTime X i) t)

theorem collisionTime_succ_le_iff {α : Type*} [Fintype α] (X : ℕ → α) (i t : ℕ) :
    collisionTime X (i + 1) ≤ t ↔ HasRepeatIn X (collisionTime X i) t := by
  classical
  refine ⟨fun hle ↦ (hasRepeatIn_collisionTime_succ X i).mono_right hle, fun ht ↦ ?_⟩
  rw [collisionTime]
  exact Nat.find_min' _ ht

theorem lt_collisionTime_succ_iff {α : Type*} [Fintype α] (X : ℕ → α) (i t : ℕ) :
    t < collisionTime X (i + 1) ↔ ¬ HasRepeatIn X (collisionTime X i) t := by
  rw [← not_le, collisionTime_succ_le_iff]

theorem collisionTime_add_two_le_succ {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    collisionTime X i + 2 ≤ collisionTime X (i + 1) := by
  rcases hasRepeatIn_collisionTime_succ X i with ⟨p, q, hp, hpq, hq, _⟩
  omega

theorem collisionTime_succ_le_add_card_add_one {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    collisionTime X (i + 1) ≤ collisionTime X i + Fintype.card α + 1 :=
  (collisionTime_succ_le_iff X i _).mpr (hasRepeatIn_add_card_add_one X (collisionTime X i))

theorem collisionTime_strictMono {α : Type*} [Fintype α] (X : ℕ → α) :
    StrictMono (collisionTime X) :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have h := collisionTime_add_two_le_succ X i
    omega

theorem collisionTime_le_mul_card_add_one {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    collisionTime X i ≤ i * (Fintype.card α + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := collisionTime_succ_le_add_card_add_one X i
    rw [Nat.succ_mul]
    omega

theorem collisionTime_comp_injective {α β : Type*} [Fintype α] [Fintype β]
    {X : ℕ → α} {f : α → β} (hf : Function.Injective f) (i : ℕ) :
    collisionTime (f ∘ X) i = collisionTime X i := by
  induction i with
  | zero => simp
  | succ i ih =>
    apply le_antisymm
    · rw [collisionTime_succ_le_iff, ih, HasRepeatIn.comp_injective hf]
      exact hasRepeatIn_collisionTime_succ X i
    · rw [collisionTime_succ_le_iff, ← HasRepeatIn.comp_injective hf, ← ih]
      exact hasRepeatIn_collisionTime_succ (f ∘ X) i

theorem collisionTime_le_of_disjoint_repeats {α : Type*} [Fintype α] (X : ℕ → α) (ℓ T : ℕ)
    (a b : ℕ → ℕ)
    (hab : ∀ r < ℓ, HasRepeatIn X (a r) (b r))
    (hstep : ∀ r, r + 1 < ℓ → b r ≤ a (r + 1))
    (hend : ∀ r < ℓ, b r ≤ T) :
    collisionTime X ℓ ≤ T := by
  suffices h : ∀ r ≤ ℓ, ∀ (_ : r < ℓ), collisionTime X r ≤ a r by
    cases ℓ with
    | zero => simp
    | succ m =>
      have hm : collisionTime X m ≤ a m := h m (Nat.le_succ m) (Nat.lt_succ_self m)
      have hle : collisionTime X (m + 1) ≤ b m :=
        (collisionTime_succ_le_iff X m (b m)).mpr ((hab m (Nat.lt_succ_self m)).mono_left hm)
      exact le_trans hle (hend m (Nat.lt_succ_self m))
  intro r
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    intro hr_le hr_lt
    have hr_prev : collisionTime X r ≤ a r := ih (Nat.le_of_succ_le hr_le) (by omega)
    have hle : collisionTime X (r + 1) ≤ b r :=
      (collisionTime_succ_le_iff X r (b r)).mpr ((hab r (by omega)).mono_left hr_prev)
    exact le_trans hle (hstep r hr_lt)

/-- Inter-collision birthday gap $\tau_{i+1} = t_{i+1} - t_i$ (`arXiv:2508.03361v1`,
Section 5.2). -/
noncomputable def birthdayGap {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) : ℕ :=
  collisionTime X (i + 1) - collisionTime X i

theorem birthdayGap_def {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    birthdayGap X i = collisionTime X (i + 1) - collisionTime X i := by
  rw [birthdayGap]

theorem two_le_birthdayGap {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    2 ≤ birthdayGap X i := by
  have h := collisionTime_add_two_le_succ X i
  rw [birthdayGap_def]
  omega

theorem birthdayGap_le_card_add_one {α : Type*} [Fintype α] (X : ℕ → α) (i : ℕ) :
    birthdayGap X i ≤ Fintype.card α + 1 := by
  have h := collisionTime_succ_le_add_card_add_one X i
  rw [birthdayGap_def]
  omega

theorem collisionTime_eq_sum_birthdayGap {α : Type*} [Fintype α] (X : ℕ → α) (ℓ : ℕ) :
    collisionTime X ℓ = ∑ i ∈ Finset.range ℓ, birthdayGap X i := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ← ih, birthdayGap_def]
    have hmono : collisionTime X ℓ ≤ collisionTime X (ℓ + 1) :=
      (collisionTime_strictMono X).monotone (Nat.le_succ ℓ)
    exact (Nat.add_sub_of_le hmono).symm

theorem birthdayGap_comp_injective {α β : Type*} [Fintype α] [Fintype β]
    {X : ℕ → α} {f : α → β} (hf : Function.Injective f) (i : ℕ) :
    birthdayGap (f ∘ X) i = birthdayGap X i := by
  simp only [birthdayGap_def, collisionTime_comp_injective hf]

/-- Lower bound of **Lemma `lem:leaves-exp`** (`arXiv:2508.03361v1`, Section 5.1): in any temporal
graph whose snapshots are generalized stars with centres `centre t ∈ K`, any walk visiting all
vertices of `L ⊆ Kᶜ` takes at least `collisionTime centre (L.card - 1)` steps. -/
theorem visitTimeFrom_noncentres_ge {V : Type*} [Fintype V]
    {G : TemporalGraph V} {K : Set V} {centre : ℕ → V}
    (hgen : ∀ t : ℕ, centre t ∈ K ∧ IsGenStarAt (centre t) (G t))
    (L : Finset V) (hLK : (L : Set V) ⊆ Kᶜ) (v₀ : V) :
    ((collisionTime centre (L.card - 1) : ℕ) : ℕ∞) ≤ visitTimeFrom G (L : Set V) v₀ := by
  classical
  by_contra hnot
  push Not at hnot
  have hpos : 0 < collisionTime centre (L.card - 1) := by
    by_contra h0
    have h0' : collisionTime centre (L.card - 1) = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero] at hnot
    exact not_lt_of_ge bot_le hnot
  let T := collisionTime centre (L.card - 1) - 1
  have hle : visitTimeFrom G (L : Set V) v₀ ≤ (T : ℕ∞) := by
    by_contra hgt
    push Not at hgt
    have hlt_all : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {T' : ℕ | ExploresIn G (L : Set V) v₀ T'},
        ((collisionTime centre (L.card - 1) : ℕ) : ℕ∞) ≤ x := by
      rintro _ ⟨T', hT', rfl⟩
      have hT_lt_T' : T < T' := by
        by_contra hle'
        exact not_le_of_gt hgt ((visitTimeFrom_le_natCast_iff G (L : Set V) v₀ T).mpr
          (exploresIn_mono (Nat.not_lt.mp hle') hT'))
      exact_mod_cast (show collisionTime centre (L.card - 1) ≤ T' by omega)
    exact not_lt_of_ge (le_sInf hlt_all) hnot
  rcases (visitTimeFrom_le_natCast_iff G (L : Set V) v₀ T).mp hle with ⟨u_end, w, hL_vis⟩
  have hL_ge2 : 2 ≤ L.card := by
    by_contra hlt2
    have : L.card - 1 = 0 := by omega
    rw [this, collisionTime_zero] at hpos
    omega
  have hex_idx : ∀ x ∈ L, ∃ m : Fin (w.length + 1), w.verts m = x := fun x hx ↦
    hL_vis (Finset.mem_coe.mpr hx)
  let firstIdx : L → Fin (w.length + 1) := fun x ↦ Finset.min'
    (Finset.univ.filter fun m : Fin (w.length + 1) ↦ w.verts m = x.1)
    ⟨Classical.choose (hex_idx x.1 x.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex_idx x.1 x.2)⟩⟩
  have hfirst_vert : ∀ x : L, w.verts (firstIdx x) = x.1 := fun x ↦ by
    have hmem := Finset.min'_mem
      (Finset.univ.filter fun m : Fin (w.length + 1) ↦ w.verts m = x.1)
      ⟨Classical.choose (hex_idx x.1 x.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex_idx x.1 x.2)⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  have hfirst_inj : Function.Injective firstIdx := fun x y hEq ↦ by
    apply Subtype.ext
    rw [← hfirst_vert x, hEq, hfirst_vert y]
  let M : Finset (Fin (w.length + 1)) := Finset.univ.image firstIdx
  have hM_card : M.card = L.card := by
    rw [Finset.card_image_of_injective _ hfirst_inj, Finset.card_univ, Fintype.card_coe]
  let m : ℕ → Fin (w.length + 1) := fun r ↦
    if hr : r < M.card then M.orderEmbOfFin rfl ⟨r, hr⟩ else Fin.last w.length
  have hm_mem : ∀ r < L.card, m r ∈ M := fun r hr ↦ by
    have hr' : r < M.card := hM_card ▸ hr
    simp only [m, hr', ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem M rfl ⟨r, hr'⟩
  have hm_strict : ∀ r, r + 1 < L.card → m r < m (r + 1) := fun r hr ↦ by
    have hr1 : r < M.card := hM_card ▸ (by omega)
    have hr2 : r + 1 < M.card := hM_card ▸ hr
    simp only [m, hr1, hr2, ↓reduceDIte]
    exact (M.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
  have hm_in_L : ∀ r < L.card, w.verts (m r) ∈ L := fun r hr ↦ by
    rcases Finset.mem_image.mp (hm_mem r hr) with ⟨x, _, hEq⟩
    rw [← hEq, hfirst_vert]
    exact x.2
  have hsub_rep : ∀ r, r + 1 < L.card →
      ∃ p q : Fin w.length, (m r).1 ≤ p.1 ∧ p < q ∧ q.1 < (m (r + 1)).1 ∧
        centre (w.times p) = centre (w.times q) := by
    intro r hr
    have hlt_m : (m r).1 < (m (r + 1)).1 := hm_strict r hr
    let d := (m (r + 1)).1 - (m r).1
    let w_sub : TemporalWalk G T (w.verts (m r)) (w.verts (m (r + 1))) :=
      { length := d
        verts := fun k ↦ w.verts ⟨(m r).1 + k.1, by omega⟩
        times := fun k ↦ w.times ⟨(m r).1 + k.1, by omega⟩
        start_eq := congrArg w.verts (Fin.ext (Nat.add_zero _))
        end_eq := by congr 1; ext; simp [d]; omega
        times_lt := fun k ↦ w.times_lt ⟨(m r).1 + k.1, by omega⟩
        times_strictMono := fun k₁ k₂ h12 ↦
          w.times_strictMono (Fin.mk_lt_mk.mpr (by omega))
        adj := fun k ↦ by
          have ha := w.adj ⟨(m r).1 + k.1, by omega⟩
          have hc1 : (⟨(m r).1 + k.1, by omega⟩ : Fin w.length).castSucc =
              ⟨(m r).1 + k.castSucc.1, by omega⟩ := by ext; rfl
          have hc2 : (⟨(m r).1 + k.1, by omega⟩ : Fin w.length).succ =
              ⟨(m r).1 + k.succ.1, by omega⟩ := by ext; simp; omega
          rw [← hc1, ← hc2]
          exact ha }
    have huL : w.verts (m r) ∈ Kᶜ := hLK (Finset.mem_coe.mpr (hm_in_L r (by omega)))
    have hvL : w.verts (m (r + 1)) ∈ Kᶜ := hLK (Finset.mem_coe.mpr (hm_in_L (r + 1) hr))
    have huv_ne : w.verts (m r) ≠ w.verts (m (r + 1)) := by
      intro hEq
      rcases Finset.mem_image.mp (hm_mem r (by omega)) with ⟨x, _, hx⟩
      rcases Finset.mem_image.mp (hm_mem (r + 1) hr) with ⟨y, _, hy⟩
      have hxy : x = y := by
        apply Subtype.ext
        rw [← hfirst_vert x, hx, hEq, ← hy, hfirst_vert y]
      subst hxy
      rw [← hx, ← hy] at hlt_m
      exact lt_irrefl _ hlt_m
    rcases temporalWalk_repeat_centre_of_genStar hgen huL hvL huv_ne w_sub with
      ⟨k₁, k₂, hk12, hceq⟩
    have hk₁ : k₁.1 < (m (r + 1)).1 - (m r).1 := k₁.2
    have hk₂ : k₂.1 < (m (r + 1)).1 - (m r).1 := k₂.2
    have hk12_val : k₁.1 < k₂.1 := hk12
    refine ⟨⟨(m r).1 + k₁.1, by omega⟩, ⟨(m r).1 + k₂.1, by omega⟩,
      Nat.le_add_right _ _, Fin.mk_lt_mk.mpr (by omega), by dsimp only; omega, hceq⟩
  let a : ℕ → ℕ := fun r ↦
    if hr : r + 1 < L.card then w.times (Classical.choose (hsub_rep r hr)) else 0
  let b : ℕ → ℕ := fun r ↦
    if hr : r + 1 < L.card then
      w.times (Classical.choose (Classical.choose_spec (hsub_rep r hr))) + 1
    else 0
  have hcol_le : collisionTime centre (L.card - 1) ≤ T := by
    refine collisionTime_le_of_disjoint_repeats centre (L.card - 1) T a b ?_ ?_ ?_
    · intro r hr
      have hr' : r + 1 < L.card := by omega
      simp only [a, b, hr', ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec (hsub_rep r hr'))
      refine ⟨w.times _, w.times _, le_rfl, w.times_strictMono hspec.2.1, Nat.lt_succ_self _,
        hspec.2.2.2⟩
    · intro r hr
      have hr1 : r + 1 < L.card := by omega
      have hr2 : (r + 1) + 1 < L.card := by omega
      simp only [a, b, hr1, hr2, ↓reduceDIte]
      have hspec1 := Classical.choose_spec (Classical.choose_spec (hsub_rep r hr1))
      have hspec2 := Classical.choose_spec (Classical.choose_spec (hsub_rep (r + 1) hr2))
      have hq_lt_p :
          Classical.choose (Classical.choose_spec (hsub_rep r hr1)) <
            Classical.choose (hsub_rep (r + 1) hr2) :=
        Fin.mk_lt_mk.mpr (lt_of_lt_of_le hspec1.2.2.1 hspec2.1)
      exact Nat.succ_le_of_lt (w.times_strictMono hq_lt_p)
    · intro r hr
      have hr' : r + 1 < L.card := by omega
      simp only [b, hr', ↓reduceDIte]
      exact Nat.succ_le_of_lt (w.times_lt _)
  omega

/-- **Lemma `lem:leaves-exp`** (`arXiv:2508.03361v1`, Section 5.1): for a temporal graph `G`
whose snapshots are stars `starAt (X t : V)` with centres `X : ℕ → K` and `L = univ \ K`
satisfying `2 ≤ L.card`, the worst-case non-centre visit time `visitTime G L` satisfies
`t_{|L| - 1} ≤ T_G(L) ≤ t_{|L|}`. -/
theorem visitTime_noncentres_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (G : TemporalGraph V) (X : ℕ → K)
    (hG : ∀ t : ℕ, G t = starAt (X t : V))
    (hL : 2 ≤ (Finset.univ \ K).card) :
    ((collisionTime X ((Finset.univ \ K).card - 1) : ℕ) : ℕ∞) ≤
      visitTime G ((Finset.univ \ K : Finset V) : Set V) ∧
    visitTime G ((Finset.univ \ K : Finset V) : Set V) ≤
      ((collisionTime X (Finset.univ \ K).card : ℕ) : ℕ∞) := by
  classical
  let L := Finset.univ \ K
  constructor
  · have hlower_v0 : ∀ v₀ : V, ((collisionTime X (L.card - 1) : ℕ) : ℕ∞) ≤
        visitTimeFrom G (L : Set V) v₀ := by
      intro v₀
      have hcomp : collisionTime (fun t ↦ (X t : V)) (L.card - 1) =
          collisionTime X (L.card - 1) :=
        collisionTime_comp_injective Subtype.val_injective (L.card - 1)
      rw [← hcomp]
      refine visitTimeFrom_noncentres_ge (K := (K : Set V)) (centre := fun t ↦ (X t : V))
        (fun t ↦ ⟨Finset.mem_coe.mpr (X t).2, by rw [hG t]; exact isGenStarAt_starAt _⟩)
        L (fun x hx ↦ by
          have hxL : x ∈ L := Finset.mem_coe.mp hx
          exact (Finset.mem_sdiff.mp hxL).2) v₀
    by_contra hnot
    push Not at hnot
    have hL_pos : 0 < L.card := by dsimp only [L]; omega
    have hv₀ : Nonempty V := by
      rcases Finset.card_pos.mp hL_pos with ⟨v, _⟩
      exact ⟨v⟩
    obtain ⟨v₀⟩ := hv₀
    have hpos : 0 < collisionTime X (L.card - 1) := by
      by_contra h0
      have h0' : collisionTime X (L.card - 1) = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.cast_zero] at hnot
      exact not_lt_of_ge bot_le hnot
    let T := collisionTime X (L.card - 1) - 1
    have hleT : visitTime G (L : Set V) ≤ (T : ℕ∞) := by
      by_contra hgt
      push Not at hgt
      have hsup : ((collisionTime X (L.card - 1) : ℕ) : ℕ∞) ≤ visitTime G (L : Set V) :=
        le_iSup_of_le v₀ (hlower_v0 v₀)
      exact not_lt_of_ge hsup hnot
    have hexp := ((visitTime_le_natCast_iff G (L : Set V) T).mp hleT) v₀
    have hle_v0 : visitTimeFrom G (L : Set V) v₀ ≤ (T : ℕ∞) :=
      (visitTimeFrom_le_natCast_iff G (L : Set V) v₀ T).mpr hexp
    have hcontra_nat : collisionTime X (L.card - 1) ≤ T :=
      Nat.cast_le.mp ((hlower_v0 v₀).trans hle_v0)
    omega
  · rw [visitTime_le_natCast_iff]
    intro v₀
    have hreach_of_rep : ∀ (a b : ℕ), HasRepeatIn X a b → ∀ (u w : V),
        ∃ p : TemporalWalk (shift G a) (b - a) u w, w ∈ p.visited := by
      rintro a b ⟨s₁, s₂, has₁, hs12, hs₂b, hceq⟩ u w
      let c : V := (X s₁ : V)
      have hc_eq : (X s₂ : V) = c := congrArg Subtype.val hceq.symm
      have hd₁_lt : s₁ - a < b - a := by omega
      have hd₂_lt : s₂ - a < b - a := by omega
      have hadj₁ : ∀ z : V, z ≠ c → (shift G a (s₁ - a)).Adj z c := fun z hzc ↦ by
        rw [shift_apply, Nat.add_sub_of_le has₁, hG s₁]
        exact (starAt_adj c z c).mpr ⟨hzc, Or.inr rfl⟩
      have hadj₂ : ∀ z : V, z ≠ c → (shift G a (s₂ - a)).Adj c z := fun z hzc ↦ by
        rw [shift_apply, Nat.add_sub_of_le (le_trans has₁ (le_of_lt hs12)), hG s₂, hc_eq]
        exact (starAt_adj c c z).mpr ⟨Ne.symm hzc, Or.inl rfl⟩
      by_cases huw : u = w
      · subst huw
        exact ⟨TemporalWalk.nil (shift G a) (b - a) u, TemporalWalk.end_mem_visited _⟩
      · by_cases huc : u = c
        · subst huc
          let p := TemporalWalk.single (G := shift G a) (T := b - a) (t := s₂ - a) hd₂_lt
            (hadj₂ w (Ne.symm huw))
          exact ⟨p, p.end_mem_visited⟩
        · by_cases hwc : w = c
          · subst hwc
            let p := TemporalWalk.single (G := shift G a) (T := b - a) (t := s₁ - a) hd₁_lt
              (hadj₁ u huc)
            exact ⟨p, p.end_mem_visited⟩
          · let p₁ := TemporalWalk.single (G := shift G a) (T := s₁ - a + 1) (t := s₁ - a)
              (Nat.lt_succ_self _) (hadj₁ u huc)
            let p₂ := TemporalWalk.single (G := shift (shift G a) (s₁ - a + 1))
              (T := (b - a) - (s₁ - a + 1)) (t := (s₂ - a) - (s₁ - a + 1)) (by omega) (by
                rw [shift_shift, shift_apply]
                have hidx : a + (s₁ - a + 1) + ((s₂ - a) - (s₁ - a + 1)) = s₂ := by omega
                rw [hidx, hG s₂, hc_eq]
                exact (starAt_adj c c w).mpr ⟨Ne.symm hwc, Or.inl rfl⟩)
            let p := (p₁.appendShift p₂).mono (by omega :
              (s₁ - a + 1) + ((b - a) - (s₁ - a + 1)) ≤ b - a)
            refine ⟨p, ?_⟩
            rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
            exact Or.inr p₂.end_mem_visited
    let e : Fin L.card ≃ L := L.equivFin.symm
    suffices hwalk : ∀ m : ℕ, (hm : m ≤ L.card) →
        ∃ (u_end : V) (w : TemporalWalk G (collisionTime X m) v₀ u_end),
          ∀ r : Fin m, (e ⟨r.1, lt_of_lt_of_le r.2 hm⟩).1 ∈ w.visited by
      rcases hwalk L.card le_rfl with ⟨u_end, w, hw⟩
      refine ⟨u_end, w, fun x hx ↦ ?_⟩
      have hxL : x ∈ L := Finset.mem_coe.mp hx
      let idx := e.symm ⟨x, hxL⟩
      have hidx_eq : (e ⟨idx.1, idx.2⟩).1 = x := by
        have : (⟨idx.1, idx.2⟩ : Fin L.card) = idx := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      rw [← hidx_eq]
      exact hw idx
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨v₀, TemporalWalk.nil G 0 v₀, fun r ↦ Fin.elim0 r⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨u_m, w₁, hw₁⟩
      have hrep := hasRepeatIn_collisionTime_succ X m
      let target := (e ⟨m, hm⟩).1
      rcases hreach_of_rep (collisionTime X m) (collisionTime X (m + 1)) hrep u_m target with
        ⟨w₂, hw₂⟩
      have htime : collisionTime X m + (collisionTime X (m + 1) - collisionTime X m) =
          collisionTime X (m + 1) :=
        Nat.add_sub_of_le ((collisionTime_strictMono X).monotone (Nat.le_succ m))
      let w := (w₁.appendShift w₂).mono (le_of_eq htime)
      refine ⟨target, w, fun r ↦ ?_⟩
      rw [TemporalWalk.visited_mono, TemporalWalk.visited_appendShift]
      by_cases hrm : r.1 < m
      · left
        exact hw₁ ⟨r.1, hrm⟩
      · right
        have hreq : r.1 = m := by omega
        have heq : (e ⟨r.1, lt_of_lt_of_le r.2 hm⟩).1 = target := by
          dsimp only [target]
          congr 2
          exact Fin.ext hreq
        rw [heq]
        exact hw₂

end Papers.arxiv_2508_03361
