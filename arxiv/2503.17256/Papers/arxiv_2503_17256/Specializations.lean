module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2503_17256.ParkingRules

import Mathlib.Data.ZMod.Basic

/-!
# Classical, `k`-Naples, and Interval Parking Specializations

This module establishes the foundational enumerative and structural specialization properties from
Section 1 of Elder et al. (`arXiv:2503.17256v1`) under standard Lean axioms:

1. **Konheim–Weiss enumeration of classical `(m, n)`-parking functions**: for `1 ≤ m ≤ n`,
   `|(classicalPF m n)| = (n + 1 - m) * (n + 1) ^ (m - 1)` via Pollak's circular-street argument on
   `ZMod (n + 1)`, specializing at `m = n` to `|(classicalPF n n)| = (n + 1) ^ (n - 1)`.
2. **Monotonicity of `k`-Naples `(m, n)`-parking functions in the backward parameter `k`**:
   increasing `k` preserves parkability via suffix-count dominance of the occupied spot sets, giving
   `PF_{m,n}(k₁) ⊆ PF_{m,n}(k₂)` for `k₁ ≤ k₂` and `PF_n(k - 1) ⊆ PF_n(k)` for `0 < k`.
3. **Characterization of `0`-interval parking functions**: a tuple `α : Fin m → Fin n` is a
   `0`-interval `(m, n)`-parking function if and only if `α` is injective; at `m = n`,
   `intervalPF n n 0` corresponds bijectively to `Equiv.Perm (Fin n)` and has cardinality `n!`.

## Main declarations

* `Papers.arxiv_2503_17256.card_classicalPF`,
  `Papers.arxiv_2503_17256.card_classicalPF_self`: Konheim–Weiss cardinality formula
  `(classicalPF m n).card = (n + 1 - m) * (n + 1) ^ (m - 1)` for `1 ≤ m ≤ n` and specialization
  `(classicalPF n n).card = (n + 1) ^ (n - 1)`.
* `Papers.arxiv_2503_17256.IsKNaplesPF.mono`,
  `Papers.arxiv_2503_17256.kNaplesPF_mono`,
  `Papers.arxiv_2503_17256.kNaplesPF_subset_succ`,
  `Papers.arxiv_2503_17256.kNaplesPFSelf_pred_subset`: monotonicity of `IsKNaplesPF`,
  `kNaplesPF`, and `kNaplesPFSelf` in the backward tolerance `k`.
* `Papers.arxiv_2503_17256.isIntervalPF_zero_iff_injective`,
  `Papers.arxiv_2503_17256.isIntervalPF_zero_self_iff_bijective`,
  `Papers.arxiv_2503_17256.intervalPFZeroEquivPerm`,
  `Papers.arxiv_2503_17256.card_intervalPF_zero_self`: injectivity/bijectivity
  characterizations of `0`-interval parking functions, canonical equivalence with
  `Equiv.Perm (Fin n)`, and factorial enumeration `(intervalPF n n 0).card = n!`.

## Source correspondence

* `arXiv:2503.17256v1`, Section 1 (p. 2): Konheim–Weiss enumeration
  `|PF_{m,n}| = (n + 1 - m)(n + 1)^{m - 1}` for `1 ≤ m ≤ n` and `|PF_n| = (n + 1)^{n - 1}`.
* `arXiv:2503.17256v1`, Section 1 (p. 2): inclusion `PF_n(k - 1) ⊆ PF_n(k)` for `0 < k` and
  general monotonicity of `PF_{m,n}(k)` in `k`.
* `arXiv:2503.17256v1`, Section 1 (p. 3): identification of `0`-interval `(n, n)`-parking
  functions with permutations `mathfrak{S}_n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Shared finset helper -/

private theorem image_univ_snoc {t : ℕ} {α : Type*} [DecidableEq α] (prev : Fin t → α) (s : α) :
    Finset.univ.image (Fin.snoc prev s) = insert s (Finset.univ.image prev) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · exact Or.inr ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last t, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

/-! ### Konheim–Weiss enumeration of classical `(m, n)`-parking functions -/

private def circDistSet {n : ℕ} (occ : Finset (ZMod (n + 1))) (b : ZMod (n + 1)) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun d ↦ b + (d : ZMod (n + 1)) ∉ occ

private theorem circDistSet_nonempty {n : ℕ} {occ : Finset (ZMod (n + 1))}
    (hcard : occ.card < n + 1) (b : ZMod (n + 1)) : (circDistSet occ b).Nonempty := by
  have hex : ∃ x : ZMod (n + 1), x ∉ occ := by
    by_contra hall
    push Not at hall
    have huniv : occ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, ZMod.card] at hcard
    exact Nat.lt_irrefl _ hcard
  obtain ⟨x, hx⟩ := hex
  refine ⟨(x - b).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt (x - b)), ?_⟩⟩
  rwa [ZMod.natCast_zmod_val, add_sub_cancel]

private def circStep {n : ℕ} (occ : Finset (ZMod (n + 1))) (b : ZMod (n + 1)) : ZMod (n + 1) :=
  if h : (circDistSet occ b).Nonempty then b + ((circDistSet occ b).min' h : ZMod (n + 1)) else b

private theorem circStep_notMem {n : ℕ} {occ : Finset (ZMod (n + 1))}
    (hcard : occ.card < n + 1) (b : ZMod (n + 1)) : circStep occ b ∉ occ := by
  have hne := circDistSet_nonempty hcard b
  dsimp [circStep]
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.min'_mem (circDistSet occ b) hne)).2

private theorem circStep_shift {n : ℕ} (occ : Finset (ZMod (n + 1))) (b s : ZMod (n + 1)) :
    circStep (occ.map ⟨(· + s), add_left_injective s⟩) (b + s) = circStep occ b + s := by
  have hset :
      circDistSet (occ.map ⟨(· + s), add_left_injective s⟩) (b + s) = circDistSet occ b := by
    ext d
    simp only [circDistSet, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine and_congr_right fun _ ↦ not_congr ⟨?_, fun h ↦ ⟨b + (d : ZMod (n + 1)), h, ?_⟩⟩
    · rintro ⟨y, hy, heq⟩
      have hy' : y = b + (d : ZMod (n + 1)) :=
        add_right_cancel (heq.trans (add_right_comm b s _))
      exact hy' ▸ hy
    · exact (add_right_comm b s (d : ZMod (n + 1))).symm
  dsimp [circStep]
  rw [hset]
  split_ifs with hne
  · exact add_right_comm b s _
  · rfl

private def circOccPrefix {m n : ℕ} (β : Fin m → ZMod (n + 1)) :
    (t : ℕ) → t ≤ m → Finset (ZMod (n + 1))
  | 0, _ => ∅
  | t + 1, ht =>
    let occ := circOccPrefix β t (Nat.le_of_succ_le ht)
    insert (circStep occ (β ⟨t, ht⟩)) occ

private def circOcc {m n : ℕ} (β : Fin m → ZMod (n + 1)) : Finset (ZMod (n + 1)) :=
  circOccPrefix β m le_rfl

private theorem card_circOccPrefix {m n : ℕ} (hmn : m ≤ n) (β : Fin m → ZMod (n + 1))
    (t : ℕ) (ht : t ≤ m) : (circOccPrefix β t ht).card = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp [circOccPrefix]
    have ht' : t ≤ m := Nat.le_of_succ_le ht
    have hcard : (circOccPrefix β t ht').card < n + 1 := by
      rw [ih ht']; omega
    rw [Finset.card_insert_of_notMem (circStep_notMem hcard _), ih ht']

private theorem card_circOcc {m n : ℕ} (hmn : m ≤ n) (β : Fin m → ZMod (n + 1)) :
    (circOcc β).card = m :=
  card_circOccPrefix hmn β m le_rfl

private theorem circOccPrefix_shift {m n : ℕ} (β : Fin m → ZMod (n + 1)) (s : ZMod (n + 1))
    (t : ℕ) (ht : t ≤ m) :
    circOccPrefix (fun c ↦ β c + s) t ht =
      (circOccPrefix β t ht).map ⟨(· + s), add_left_injective s⟩ := by
  induction t with
  | zero => simp [circOccPrefix]
  | succ t ih =>
    dsimp [circOccPrefix]
    rw [ih (Nat.le_of_succ_le ht), circStep_shift, Finset.map_insert]
    rfl

private theorem circOcc_shift {m n : ℕ} (β : Fin m → ZMod (n + 1)) (s : ZMod (n + 1)) :
    circOcc (fun c ↦ β c + s) = (circOcc β).map ⟨(· + s), add_left_injective s⟩ :=
  circOccPrefix_shift β s m le_rfl

private theorem circOccPrefix_mono {m n : ℕ} (β : Fin m → ZMod (n + 1)) {t₁ t₂ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ m) :
    circOccPrefix β t₁ (h₁₂.trans ht₂) ⊆ circOccPrefix β t₂ ht₂ := by
  induction t₂ with
  | zero =>
    have ht₁ : t₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
    subst ht₁; exact Finset.Subset.refl _
  | succ t₂ ih =>
    rcases Nat.of_le_succ h₁₂ with hle | rfl
    · exact (ih hle (Nat.le_of_succ_le ht₂)).trans (Finset.subset_insert _ _)
    · exact Finset.Subset.refl _

private def embSpot {n : ℕ} : Fin n ↪ ZMod (n + 1) where
  toFun s := ((s : ℕ) : ZMod (n + 1))
  inj' s₁ s₂ h := by
    have hv := congrArg ZMod.val h
    dsimp at hv
    rw [ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s₁.2),
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s₂.2)] at hv
    exact Fin.ext hv

private theorem embSpot_apply {n : ℕ} (s : Fin n) :
    embSpot s = ((s : ℕ) : ZMod (n + 1)) := rfl

private theorem natCast_notMem_map_embSpot {n : ℕ} (occ : Finset (Fin n)) :
    (n : ZMod (n + 1)) ∉ occ.map embSpot := by
  rw [Finset.mem_map]
  rintro ⟨s, _, hs⟩
  have hv := congrArg ZMod.val hs
  rw [embSpot_apply, ZMod.val_natCast_of_lt (Nat.lt_succ_of_lt s.2),
    ZMod.val_natCast_of_lt (Nat.lt_succ_self n)] at hv
  exact Nat.ne_of_lt s.2 hv

private theorem circStep_of_notMem {n : ℕ} {occ : Finset (ZMod (n + 1))} {b : ZMod (n + 1)}
    (hb : b ∉ occ) : circStep occ b = b := by
  have h0 : 0 ∈ circDistSet occ b := by
    simp [circDistSet, hb]
  have hne : (circDistSet occ b).Nonempty := ⟨0, h0⟩
  have hmin : (circDistSet occ b).min' hne = 0 :=
    Nat.eq_zero_of_le_zero (Finset.min'_le _ 0 h0)
  dsimp [circStep]
  simp only [hne, ↓reduceDIte, hmin, Nat.cast_zero, add_zero]

private theorem circStep_map_embSpot_of_some {n : ℕ} {occ : Finset (Fin n)} {a s : Fin n}
    (h : pullbackStep 0 (n - 1) occ a = some s) :
    circStep (occ.map embSpot) (embSpot a) = embSpot s := by
  rw [← classicalStep_eq_pullbackStep, classicalStep_def] at h
  let avail := Finset.univ.filter fun t : Fin n ↦ t ∉ occ ∧ a ≤ t
  change (if ha : avail.Nonempty then some (avail.min' ha) else none) = some s at h
  split_ifs at h with ha
  injection h with hs
  subst hs
  let s₀ := avail.min' ha
  obtain ⟨_, hs₀_not, has₀⟩ := Finset.mem_filter.mp (Finset.min'_mem avail ha)
  change s₀ ∉ occ at hs₀_not
  change a ≤ s₀ at has₀
  let d₀ : ℕ := (s₀ : ℕ) - (a : ℕ)
  have hd₀_eq : embSpot a + (d₀ : ZMod (n + 1)) = embSpot s₀ := by
    rw [embSpot_apply, embSpot_apply, ← Nat.cast_add, show (a : ℕ) + d₀ = (s₀ : ℕ) by omega]
  have hd₀_mem : d₀ ∈ circDistSet (occ.map embSpot) (embSpot a) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [hd₀_eq, Finset.mem_map]
    rintro ⟨t, ht, hts⟩
    have hts' : t = s₀ := embSpot.injective hts
    exact hs₀_not (hts' ▸ ht)
  have hne : (circDistSet (occ.map embSpot) (embSpot a)).Nonempty := ⟨d₀, hd₀_mem⟩
  have hmin : (circDistSet (occ.map embSpot) (embSpot a)).min' hne = d₀ := by
    refine le_antisymm (Finset.min'_le _ d₀ hd₀_mem) (Finset.le_min' _ hne d₀ fun d hd ↦ ?_)
    by_contra hlt
    have hd_lt : d < d₀ := lt_of_not_ge hlt
    let t : Fin n := ⟨(a : ℕ) + d, by omega⟩
    have ht_eq : embSpot a + (d : ZMod (n + 1)) = embSpot t := by
      rw [embSpot_apply, embSpot_apply, ← Nat.cast_add]
    have ht_not : t ∉ occ := by
      intro hto
      exact (Finset.mem_filter.mp hd).2 (ht_eq ▸ Finset.mem_map_of_mem embSpot hto)
    have hle : s₀ ≤ t :=
      Finset.min'_le avail t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_not, by
        simp [Fin.le_def, t]⟩)
    simp only [Fin.le_def, t] at hle
    omega
  dsimp [circStep]
  simp only [hne, ↓reduceDIte]
  rw [hmin, hd₀_eq]

private theorem circStep_map_embSpot_of_none {n : ℕ} {occ : Finset (Fin n)} {a : Fin n}
    (h : pullbackStep 0 (n - 1) occ a = none) :
    circStep (occ.map embSpot) (embSpot a) = (n : ZMod (n + 1)) := by
  have hall := pullbackStep_eq_none_iff.mp h
  let d₀ : ℕ := n - (a : ℕ)
  have hd₀_eq : embSpot a + (d₀ : ZMod (n + 1)) = (n : ZMod (n + 1)) := by
    rw [embSpot_apply, ← Nat.cast_add, show (a : ℕ) + d₀ = n by omega]
  have hd₀_mem : d₀ ∈ circDistSet (occ.map embSpot) (embSpot a) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [hd₀_eq]
    exact natCast_notMem_map_embSpot occ
  have hne : (circDistSet (occ.map embSpot) (embSpot a)).Nonempty := ⟨d₀, hd₀_mem⟩
  have hmin : (circDistSet (occ.map embSpot) (embSpot a)).min' hne = d₀ := by
    refine le_antisymm (Finset.min'_le _ d₀ hd₀_mem) (Finset.le_min' _ hne d₀ fun d hd ↦ ?_)
    by_contra hlt
    have hd_lt : d < d₀ := lt_of_not_ge hlt
    let t : Fin n := ⟨(a : ℕ) + d, by omega⟩
    have ht_mem : t ∈ occ := hall t (by simp [t]) (by simp [t]; omega)
    have ht_eq : embSpot a + (d : ZMod (n + 1)) = embSpot t := by
      rw [embSpot_apply, embSpot_apply, ← Nat.cast_add]
    exact (Finset.mem_filter.mp hd).2 (ht_eq ▸ Finset.mem_map_of_mem embSpot ht_mem)
  dsimp [circStep]
  simp only [hne, ↓reduceDIte]
  rw [hmin, hd₀_eq]

private theorem circOccPrefix_comp_embSpot {m n : ℕ} (α : Fin m → Fin n) (t : ℕ) (ht : t ≤ m) :
    match pullbackPrefix 0 (n - 1) α t ht with
    | some pos => circOccPrefix (fun c ↦ embSpot (α c)) t ht = (Finset.univ.image pos).map embSpot
    | none => (n : ZMod (n + 1)) ∈ circOccPrefix (fun c ↦ embSpot (α c)) t ht := by
  induction t with
  | zero => simp [pullbackPrefix_zero, circOccPrefix]
  | succ t ih =>
    rw [pullbackPrefix_succ]
    have ht' : t ≤ m := Nat.le_of_succ_le ht
    have ih' := ih ht'
    cases hp : pullbackPrefix 0 (n - 1) α t ht' with
    | none =>
      rw [hp] at ih'
      dsimp [circOccPrefix]
      exact Finset.mem_insert_of_mem ih'
    | some prev =>
      rw [hp] at ih'
      dsimp only
      cases hs : pullbackStep 0 (n - 1) (Finset.univ.image prev) (α ⟨t, ht⟩) with
      | none =>
        dsimp [circOccPrefix]
        rw [ih', circStep_map_embSpot_of_none hs]
        exact Finset.mem_insert_self _ _
      | some s =>
        dsimp [circOccPrefix]
        rw [ih', circStep_map_embSpot_of_some hs, ← Finset.map_insert, ← image_univ_snoc]

private theorem notMem_circOcc_comp_embSpot_iff {m n : ℕ} (α : Fin m → Fin n) :
    (n : ZMod (n + 1)) ∉ circOcc (fun c ↦ embSpot (α c)) ↔ α ∈ classicalPF m n := by
  rw [classicalPF_eq_pullbackPF, mem_pullbackPF, isPullbackPF_iff, pullbackPositions_def]
  have h := circOccPrefix_comp_embSpot α m le_rfl
  cases hp : pullbackPrefix 0 (n - 1) α m le_rfl with
  | none =>
    rw [hp] at h
    simp [circOcc, h]
  | some pos =>
    rw [hp] at h
    simp only [Option.some.injEq, exists_eq', iff_true]
    change (n : ZMod (n + 1)) ∉ circOccPrefix (fun c ↦ embSpot (α c)) m le_rfl
    rw [h]
    exact natCast_notMem_map_embSpot _

private theorem mem_circOcc_of_apply_eq_natCast {m n : ℕ} {γ : Fin m → ZMod (n + 1)} {c : Fin m}
    (hc : γ c = (n : ZMod (n + 1))) : (n : ZMod (n + 1)) ∈ circOcc γ := by
  have hsub : circOccPrefix γ (c.1 + 1) c.2 ⊆ circOcc γ :=
    circOccPrefix_mono γ c.2 le_rfl
  refine hsub ?_
  dsimp [circOccPrefix]
  let occ := circOccPrefix γ c.1 (Nat.le_of_succ_le c.2)
  by_cases hmem : (n : ZMod (n + 1)) ∈ occ
  · exact Finset.mem_insert_of_mem hmem
  · rw [hc, circStep_of_notMem hmem]
    exact Finset.mem_insert_self _ _

private theorem card_filter_notMem_circOcc (m n : ℕ) :
    (Finset.univ.filter fun γ : Fin m → ZMod (n + 1) ↦ (n : ZMod (n + 1)) ∉ circOcc γ).card =
      (classicalPF m n).card := by
  refine (Finset.card_bij (fun α _ c ↦ embSpot (α c))
    (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (notMem_circOcc_comp_embSpot_iff α).mpr hα⟩)
    (fun α₁ _ α₂ _ h ↦ funext fun c ↦ embSpot.injective (congrFun h c))
    (fun γ hγ ↦ ?_)).symm
  have hnot : (n : ZMod (n + 1)) ∉ circOcc γ := (Finset.mem_filter.mp hγ).2
  have hlt : ∀ c : Fin m, (γ c).val < n := fun c ↦ by
    have hlt1 : (γ c).val < n + 1 := ZMod.val_lt (γ c)
    have hne : (γ c).val ≠ n := fun hv ↦ hnot (mem_circOcc_of_apply_eq_natCast (by
      rw [← ZMod.natCast_zmod_val (γ c), hv]))
    omega
  let α : Fin m → Fin n := fun c ↦ ⟨(γ c).val, hlt c⟩
  have hemb : (fun c ↦ embSpot (α c)) = γ := funext fun c ↦ by
    rw [embSpot_apply]
    exact ZMod.natCast_zmod_val (γ c)
  exact ⟨α, (notMem_circOcc_comp_embSpot_iff α).mp (hemb.symm ▸ hnot), hemb⟩

/-- **Konheim–Weiss theorem**: for `1 ≤ m ≤ n`, the number of classical `(m, n)`-parking functions
is `(n + 1 - m) * (n + 1) ^ (m - 1)`. -/
theorem card_classicalPF {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (classicalPF m n).card = (n + 1 - m) * (n + 1) ^ (m - 1) := by
  classical
  let P : Finset ((Fin m → ZMod (n + 1)) × ZMod (n + 1)) :=
    Finset.univ.filter fun p ↦ (n : ZMod (n + 1)) ∉ circOcc (fun c ↦ p.1 c + p.2)
  let G : Finset (Fin m → ZMod (n + 1)) :=
    Finset.univ.filter fun γ ↦ (n : ZMod (n + 1)) ∉ circOcc γ
  have hP_prod : P.card = G.card * (n + 1) := by
    have hbij : P.card = (G ×ˢ (Finset.univ : Finset (ZMod (n + 1)))).card := by
      refine Finset.card_bij (fun p _ ↦ (fun c ↦ p.1 c + p.2, p.2))
        (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩)
        (fun p₁ _ p₂ _ h ↦ ?_)
        (fun q hq ↦ ⟨(fun c ↦ q.1 c - q.2, q.2), ?_, ?_⟩)
      · injection h with h1 h2
        ext c
        · simpa [h2] using congrFun h1 c
        · exact h2
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
      · ext c <;> simp
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  have hfiber : ∀ β : Fin m → ZMod (n + 1),
      (P.filter fun p ↦ p.1 = β).card = n + 1 - m := fun β ↦ by
    have hbij₁ : (P.filter fun p ↦ p.1 = β).card =
        (Finset.univ.filter fun s : ZMod (n + 1) ↦
          (n : ZMod (n + 1)) ∉ circOcc (fun c ↦ β c + s)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2)
        (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext
          ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
        (fun s hs ↦ ⟨(β, s), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩, rfl⟩)
      obtain ⟨hpP, rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpP).2⟩
    have hbij₂ : (Finset.univ.filter fun s : ZMod (n + 1) ↦
          (n : ZMod (n + 1)) ∉ circOcc (fun c ↦ β c + s)).card =
        (Finset.univ \ circOcc β).card := by
      refine Finset.card_bij (fun s _ ↦ (n : ZMod (n + 1)) - s)
        (fun s hs ↦ ?_)
        (fun _ _ _ _ h ↦ by simpa [sub_eq_add_neg] using h)
        (fun x hx ↦ ⟨(n : ZMod (n + 1)) - x, ?_, sub_sub_self _ _⟩)
      · rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_filter.mp hs).2 ?_⟩
        rw [circOcc_shift, Finset.mem_map]
        exact ⟨(n : ZMod (n + 1)) - s, hmem, sub_add_cancel _ _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        rw [circOcc_shift, Finset.mem_map] at hmem
        obtain ⟨y, hy, hyeq⟩ := hmem
        have hyx : y = x :=
          add_right_cancel (hyeq.trans ((add_comm x _).trans (sub_add_cancel _ x)).symm)
        exact (Finset.mem_sdiff.mp hx).2 (hyx ▸ hy)
    rw [hbij₁, hbij₂, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ZMod.card, card_circOcc hmn β]
  have hP_sum : P.card = (n + 1) ^ m * (n + 1 - m) := by
    have hmaps : ∀ p ∈ P, p.1 ∈ (Finset.univ : Finset (Fin m → ZMod (n + 1))) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun β _ ↦ hfiber β), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card]
  have hpow : (n + 1) ^ m * (n + 1 - m) = ((n + 1 - m) * (n + 1) ^ (m - 1)) * (n + 1) := by
    have hp : (n + 1) ^ m = (n + 1) ^ (m - 1) * (n + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hp]
    ac_rfl
  rw [← card_filter_notMem_circOcc]
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) ?_
  change G.card * (n + 1) = ((n + 1 - m) * (n + 1) ^ (m - 1)) * (n + 1)
  rw [← hP_prod, hP_sum, hpow]

/-- On `m = n` cars and spots, the number of classical parking functions is `(n + 1) ^ (n - 1)`. -/
theorem card_classicalPF_self (n : ℕ) :
    (classicalPF n n).card = (n + 1) ^ (n - 1) := by
  rw [classicalPF_self_eq_parkingFunctions, Combinatorics.card_parkingFunctions]

/-! ### Monotonicity of `k`-Naples `(m, n)`-parking functions in `k` -/

private def SuffixDom {n : ℕ} (B A : Finset (Fin n)) : Prop :=
  B.card = A.card ∧
    ∀ j : ℕ, (B.filter fun x : Fin n ↦ j ≤ (x : ℕ)).card ≤
      (A.filter fun x : Fin n ↦ j ≤ (x : ℕ)).card

private theorem card_filter_ge_split {n : ℕ} (C : Finset (Fin n)) {p q : ℕ} (hpq : p ≤ q) :
    (C.filter fun x : Fin n ↦ p ≤ (x : ℕ)).card =
      (C.filter fun x : Fin n ↦ p ≤ (x : ℕ) ∧ (x : ℕ) < q).card +
        (C.filter fun x : Fin n ↦ q ≤ (x : ℕ)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hx, hp⟩ ↦
        if hlt : (x : ℕ) < q then Or.inl ⟨hx, hp, hlt⟩ else Or.inr ⟨hx, le_of_not_gt hlt⟩,
      fun h ↦ h.elim (fun ⟨hx, hp, _⟩ ↦ ⟨hx, hp⟩) (fun ⟨hx, hq⟩ ↦ ⟨hx, hpq.trans hq⟩)⟩
  · exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      not_le_of_gt (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2

private theorem forall_mem_of_card_filter_ge {n : ℕ} {X Y : Finset (Fin n)} (P : Fin n → Prop)
    [DecidablePred P] (hX : ∀ t : Fin n, P t → t ∈ X)
    (hle : (X.filter P).card ≤ (Y.filter P).card) : ∀ t : Fin n, P t → t ∈ Y := by
  have hXeq : X.filter P = Finset.univ.filter P := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun ht ↦ ⟨hX t ht, ht⟩⟩
  rw [hXeq] at hle
  have hYeq : Y.filter P = Finset.univ.filter P :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter P (Finset.subset_univ Y)) hle
  intro t ht
  have hmem : t ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
  rw [← hYeq] at hmem
  exact (Finset.mem_filter.mp hmem).1

private theorem naples_step_suffixDom {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {B A : Finset (Fin n)}
    (hdom : SuffixDom B A) {a sA : Fin n} (hsA : pullbackStep k₁ (n - 1) A a = some sA) :
    ∃ sB : Fin n, pullbackStep k₂ (n - 1) B a = some sB ∧
      SuffixDom (insert sB B) (insert sA A) := by
  have hsA_not : sA ∉ A := pullbackStep_notMem hsA
  have hsA_ge : (a : ℕ) - k₁ ≤ (sA : ℕ) := (pullbackStep_bounds hsA).1
  cases hsB_opt : pullbackStep k₂ (n - 1) B a with
  | none =>
    exfalso
    have hallB : ∀ t : Fin n, (a : ℕ) - k₁ ≤ (t : ℕ) → t ∈ B := fun t ht ↦
      pullbackStep_eq_none_iff.mp hsB_opt t (by omega) (by omega)
    have hallA := forall_mem_of_card_filter_ge (fun t : Fin n ↦ (a : ℕ) - k₁ ≤ (t : ℕ))
      hallB (hdom.2 ((a : ℕ) - k₁))
    exact hsA_not (hallA sA hsA_ge)
  | some sB =>
    have hsB_not : sB ∉ B := pullbackStep_notMem hsB_opt
    refine ⟨sB, rfl, ?_, fun j ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hsB_not, Finset.card_insert_of_notMem hsA_not, hdom.1]
    · have hcard_ins : ∀ (C : Finset (Fin n)) (s : Fin n), s ∉ C →
          ((insert s C).filter fun x : Fin n ↦ j ≤ (x : ℕ)).card =
            (C.filter fun x : Fin n ↦ j ≤ (x : ℕ)).card + if j ≤ (s : ℕ) then 1 else 0 := by
        intro C s hs
        rw [Finset.filter_insert]
        split_ifs with hjs
        · rw [Finset.card_insert_of_notMem (fun hm ↦ hs (Finset.mem_filter.mp hm).1)]
        · omega
      rw [hcard_ins B sB hsB_not, hcard_ins A sA hsA_not]
      have hle_j := hdom.2 j
      by_cases hbad : (B.filter fun x : Fin n ↦ j ≤ (x : ℕ)).card =
          (A.filter fun x : Fin n ↦ j ≤ (x : ℕ)).card ∧ j ≤ (sB : ℕ) ∧ (sA : ℕ) < j
      · exfalso
        obtain ⟨heq, hj_sB, hsA_j⟩ := hbad
        rcases le_or_gt sB a with hsBa | hasB
        · let q : ℕ := (a : ℕ) + 1
          have hjq : j ≤ q := by omega
          have hsa : sA ≤ a := Fin.le_def.mpr (by omega)
          have hallA : ∀ t : Fin n, j ≤ (t : ℕ) ∧ (t : ℕ) < q → t ∈ A := fun t ⟨hjt, htq⟩ ↦
            ((pullbackStep_eq_some_iff_back hsa).mp hsA).2.2 t
              (Fin.lt_def.mpr (by omega)) (Fin.le_def.mpr (by omega))
          have hspB := card_filter_ge_split B hjq
          have hspA := card_filter_ge_split A hjq
          have hle_q := hdom.2 q
          have hmid : (A.filter fun x : Fin n ↦ j ≤ (x : ℕ) ∧ (x : ℕ) < q).card ≤
              (B.filter fun x : Fin n ↦ j ≤ (x : ℕ) ∧ (x : ℕ) < q).card := by omega
          have hallB := forall_mem_of_card_filter_ge
            (fun t : Fin n ↦ j ≤ (t : ℕ) ∧ (t : ℕ) < q) hallA hmid
          exact hsB_not (hallB sB ⟨hj_sB, by omega⟩)
        · let p : ℕ := (a : ℕ) - k₂
          have hpj : p ≤ j := by omega
          obtain ⟨_, _, hbackB, hfwdB⟩ := (pullbackStep_eq_some_iff_fwd hasB).mp hsB_opt
          have hallB : ∀ t : Fin n, p ≤ (t : ℕ) ∧ (t : ℕ) < j → t ∈ B := fun t ⟨hpt, htj⟩ ↦ by
            rcases le_or_gt t a with hta | hat
            · exact hbackB t hpt hta
            · exact hfwdB t hat (Fin.lt_def.mpr (by omega))
          have hspB := card_filter_ge_split B hpj
          have hspA := card_filter_ge_split A hpj
          have hle_p := hdom.2 p
          have hmid : (B.filter fun x : Fin n ↦ p ≤ (x : ℕ) ∧ (x : ℕ) < j).card ≤
              (A.filter fun x : Fin n ↦ p ≤ (x : ℕ) ∧ (x : ℕ) < j).card := by omega
          have hallA := forall_mem_of_card_filter_ge
            (fun t : Fin n ↦ p ≤ (t : ℕ) ∧ (t : ℕ) < j) hallB hmid
          exact hsA_not (hallA sA ⟨by omega, hsA_j⟩)
      · split_ifs <;> omega

private theorem pullbackPrefix_naples_mono {m n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (α : Fin m → Fin n)
    (t : ℕ) (ht : t ≤ m) {pos₁ : Fin t → Fin n}
    (h₁ : pullbackPrefix k₁ (n - 1) α t ht = some pos₁) :
    ∃ pos₂ : Fin t → Fin n, pullbackPrefix k₂ (n - 1) α t ht = some pos₂ ∧
      SuffixDom (Finset.univ.image pos₂) (Finset.univ.image pos₁) := by
  induction t with
  | zero =>
    rw [pullbackPrefix_zero, Option.some.injEq] at h₁
    subst h₁
    exact ⟨Fin.elim0, rfl, rfl, fun _ ↦ le_rfl⟩
  | succ t ih =>
    rw [pullbackPrefix_succ] at h₁ ⊢
    have ht' : t ≤ m := Nat.le_of_succ_le ht
    cases hp₁ : pullbackPrefix k₁ (n - 1) α t ht' with
    | none => simp [hp₁] at h₁
    | some prev₁ =>
      simp only [hp₁] at h₁
      cases hs₁ : pullbackStep k₁ (n - 1) (Finset.univ.image prev₁) (α ⟨t, ht⟩) with
      | none => simp [hs₁] at h₁
      | some s₁ =>
        simp only [hs₁, Option.some.injEq] at h₁
        subst h₁
        obtain ⟨prev₂, hp₂, hdom⟩ := ih ht' hp₁
        obtain ⟨s₂, hs₂, hdom'⟩ := naples_step_suffixDom hk hdom hs₁
        refine ⟨Fin.snoc prev₂ s₂, by simp [hp₂, hs₂], ?_⟩
        rwa [image_univ_snoc, image_univ_snoc]

/-- **Monotonicity of `IsKNaplesPF` in `k`**: if all `m` cars park under the `k₁`-Naples rule and
`k₁ ≤ k₂`, then all `m` cars also park under the `k₂`-Naples rule. -/
theorem IsKNaplesPF.mono {m n k₁ k₂ : ℕ} {α : Fin m → Fin n} (hk : k₁ ≤ k₂)
    (hα : IsKNaplesPF k₁ α) : IsKNaplesPF k₂ α := by
  rw [isKNaplesPF_iff_isPullbackPF k₁ le_rfl, isPullbackPF_iff, pullbackPositions_def] at hα
  rw [isKNaplesPF_iff_isPullbackPF k₂ le_rfl, isPullbackPF_iff, pullbackPositions_def]
  obtain ⟨pos₁, hpos₁⟩ := hα
  obtain ⟨pos₂, hpos₂, _⟩ := pullbackPrefix_naples_mono hk α m le_rfl hpos₁
  exact ⟨pos₂, hpos₂⟩

/-- **Monotonicity of `kNaplesPF` in `k`**: for `k₁ ≤ k₂`, `PF_{m,n}(k₁) ⊆ PF_{m,n}(k₂)`. -/
theorem kNaplesPF_mono {m n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kNaplesPF m n k₁ ⊆ kNaplesPF m n k₂ := fun _ hα ↦
  mem_kNaplesPF.mpr ((mem_kNaplesPF.mp hα).mono hk)

/-- Increasing the backward parameter by `1` enlarges the set of `k`-Naples `(m, n)`-parking
functions: `PF_{m,n}(k) ⊆ PF_{m,n}(k + 1)`. -/
theorem kNaplesPF_subset_succ (m n k : ℕ) :
    kNaplesPF m n k ⊆ kNaplesPF m n (k + 1) :=
  kNaplesPF_mono (Nat.le_succ k)

/-- For `0 < k`, every `(k - 1)`-Naples parking function of length `n` is a `k`-Naples parking
function of length `n`: `PF_n(k - 1) ⊆ PF_n(k)`. -/
theorem kNaplesPFSelf_pred_subset {n k : ℕ} (hk : 0 < k) :
    kNaplesPFSelf n (k - 1) ⊆ kNaplesPFSelf n k := by
  rw [kNaplesPFSelf_def, kNaplesPFSelf_def, ← Nat.sub_add_cancel hk]
  exact kNaplesPF_subset_succ n n (k - 1)

/-! ### `0`-interval parking functions and permutations `mathfrak{S}_n` -/

private theorem pullbackStep_zero_zero_eq_some_iff {n : ℕ} {occ : Finset (Fin n)} {a s : Fin n} :
    pullbackStep 0 0 occ a = some s ↔ s = a ∧ a ∉ occ := by
  constructor
  · intro h
    have hb := pullbackStep_bounds h
    have hs : s = a := Fin.ext (by omega)
    exact ⟨hs, hs ▸ pullbackStep_notMem h⟩
  · rintro ⟨rfl, ha⟩
    exact pullbackStep_eq_some_of_notMem 0 0 ha

/-- A preference tuple `α : Fin m → Fin n` is a `0`-interval `(m, n)`-parking function if and only
if `α` is injective (all cars prefer distinct spots). -/
theorem isIntervalPF_zero_iff_injective {m n : ℕ} (α : Fin m → Fin n) :
    IsIntervalPF 0 α ↔ Function.Injective α := by
  rw [isIntervalPF_iff]
  constructor
  · rintro ⟨pos, hpos⟩
    have hinj := injective_of_pullbackPositions_eq_some hpos
    have hall := pullbackPositions_eq_some_iff.mp hpos
    have hpeq : pos = α := funext fun c ↦ (pullbackStep_zero_zero_eq_some_iff.mp (hall c)).1
    exact hpeq ▸ hinj
  · intro hinj
    refine ⟨α, pullbackPositions_eq_some_iff.mpr fun c ↦
      pullbackStep_zero_zero_eq_some_iff.mpr ⟨rfl, ?_⟩⟩
    rw [Finset.mem_image]
    rintro ⟨d, hd, hda⟩
    exact ne_of_lt (Finset.mem_filter.mp hd).2 (hinj hda)

/-- On `n` cars and `n` spots, `α : Fin n → Fin n` is a `0`-interval parking function if and only
if `α` is bijective. -/
theorem isIntervalPF_zero_self_iff_bijective {n : ℕ} (α : Fin n → Fin n) :
    IsIntervalPF 0 α ↔ Function.Bijective α :=
  (isIntervalPF_zero_iff_injective α).trans Finite.injective_iff_bijective

/-- Canonical equivalence between the `0`-interval `(n, n)`-parking functions `intervalPF n n 0`
and permutations `Equiv.Perm (Fin n)`. -/
def intervalPFZeroEquivPerm (n : ℕ) :
    {α // α ∈ intervalPF n n 0} ≃ Equiv.Perm (Fin n) where
  toFun α :=
    have hbij : Function.Bijective α.1 :=
      (isIntervalPF_zero_self_iff_bijective α.1).mp
        (isIntervalPF_iff.mpr (isPullbackPF_iff.mp (mem_intervalPF.mp α.2)))
    { toFun := α.1
      invFun := fun j ↦
        let s := Finset.univ.filter fun i : Fin n ↦ α.1 i = j
        have hs : s.Nonempty :=
          let ⟨i, hi⟩ := hbij.2 j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        s.min' hs
      left_inv := fun i ↦ by
        let s := Finset.univ.filter fun k : Fin n ↦ α.1 k = α.1 i
        have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
        exact hbij.1 (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
      right_inv := fun j ↦ by
        let s := Finset.univ.filter fun i : Fin n ↦ α.1 i = j
        have hs : s.Nonempty :=
          let ⟨i, hi⟩ := hbij.2 j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2 }
  invFun σ :=
    ⟨⇑σ, mem_intervalPF.mpr (isPullbackPF_iff.mpr
      (isIntervalPF_iff.mp ((isIntervalPF_zero_self_iff_bijective σ).mpr σ.bijective)))⟩
  left_inv α := by ext i; rfl
  right_inv σ := by ext i; rfl

@[simp, grind =]
theorem intervalPFZeroEquivPerm_apply {n : ℕ} (α : {α // α ∈ intervalPF n n 0}) (i : Fin n) :
    intervalPFZeroEquivPerm n α i = α.1 i := rfl

@[simp, grind =]
theorem intervalPFZeroEquivPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (intervalPFZeroEquivPerm n).symm σ =
      ⟨⇑σ, mem_intervalPF.mpr (isPullbackPF_iff.mpr
        (isIntervalPF_iff.mp ((isIntervalPF_zero_self_iff_bijective σ).mpr σ.bijective)))⟩ := rfl

/-- The number of `0`-interval `(n, n)`-parking functions is `n!`. -/
theorem card_intervalPF_zero_self (n : ℕ) :
    (intervalPF n n 0).card = n.factorial := by
  have hcard := Fintype.card_congr (intervalPFZeroEquivPerm n)
  rwa [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hcard

end Papers.arxiv_2503_17256
