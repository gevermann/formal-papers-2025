module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando Bellante, Martin Plávala,
   Alessandro Luongo, "The Generalized Skew Spectrum of Graphs", arXiv:2505.23609 (v1),
   https://arxiv.org/abs/2505.23609. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2505_23609.Defs
public import Papers.arxiv_2505_23609.QuotientReduction
public import Papers.arxiv_2505_23609.Sparsity

/-!
# Element Distinctness, Element Ordering, and Set-vs-Multiset Counterexamples

Formalizes Section 4.1 element distinctness and element ordering (`paper.tex:544–562`,
Theorem 4.5 and Theorem 4.6) together with exact generalizations and genuine-carrier
counterexamples under standard Lean axioms:

1. **Idempotent-range and `{0, 1}` distinctness** (Theorem 4.5): general `shiftOrbitSet`
   invariance for idempotent-valued multi-orbit signals, arbitrary insertion-position invariance
   `element_distinctness_insertNth_kSpectrum` / `reducedKSpectrum`, and appended specialization.
2. **Permutation, multiset, and set ordering invariance** (Theorem 4.6): arbitrary multi-orbit
   permutation invariance `element_ordering_perm`, single-orbit multiset invariance
   `element_ordering_multiset`, duplicate-free set invariance
   `element_ordering_set_of_injective`, and Boolean set invariance
   `element_ordering_set_of_bool`.
3. **Real and loopless-graph counterexamples to duplicate-insensitive set invariance**:
   `exists_same_set_kSpectrum_eq_yet_ne` on $S_3$ ($k = 5$) and
   `exists_same_set_loopless_graph_kSpectrum_eq_yet_ne` via $4$-vertex loopless real-weighted
   graphs.
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2505_23609
open Equiv (Perm swap)
open Representation

section DistinctnessAndOrdering

/-- Finite set of `(shift, orbit)` pairs visited by `kSpectrumRFun` at order $k \ge 2$:
$\{(1, I_{k-2})\} \cup \{(G_{k-2}(l), I_l) : l \in \mathrm{Fin}(k - 2)\}$. -/
def shiftOrbitSet {G : Type*} [One G] [DecidableEq G]
    (k d : ℕ) (hk : 2 ≤ k) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d) :
    Finset (G × Fin d) :=
  insert (1, I ⟨k - 2, by omega⟩)
    (Finset.univ.image fun l : Fin (k - 2) ↦ (Gtuple l, I ⟨l.1, by omega⟩))

theorem shiftOrbitSet_def {G : Type*} [One G] [DecidableEq G]
    (k d : ℕ) (hk : 2 ≤ k) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d) :
    shiftOrbitSet k d hk Gtuple I =
      insert (1, I ⟨k - 2, by omega⟩)
        (Finset.univ.image fun l : Fin (k - 2) ↦ (Gtuple l, I ⟨l.1, by omega⟩)) := (rfl)

@[simp, grind =]
theorem mem_shiftOrbitSet_iff {G : Type*} [One G] [DecidableEq G]
    {k d : ℕ} {hk : 2 ≤ k} {Gtuple : Fin (k - 2) → G} {I : Fin k → Fin d}
    {p : G × Fin d} :
    p ∈ shiftOrbitSet k d hk Gtuple I ↔
      p = (1, I ⟨k - 2, by omega⟩) ∨
        ∃ l : Fin (k - 2), (Gtuple l, I ⟨l.1, by omega⟩) = p := by
  simp [shiftOrbitSet_def]

private lemma prod_univ_insert_eq_prod_image_of_idempotent {α M : Type*} [CommMonoid M]
    [DecidableEq α] {φ : α → M} (hφ : ∀ x, IsIdempotentElem (φ x))
    {ι : Type*} [Fintype ι] (p : ι → α) (x₀ : α) :
    φ x₀ * ∏ i : ι, φ (p i) = ∏ x ∈ insert x₀ (Finset.univ.image p), φ x := by
  classical
  have himg : ∀ s : Finset ι, ∏ i ∈ s, φ (p i) = ∏ x ∈ s.image p, φ x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.image_insert]
      by_cases hp : p a ∈ s.image p
      · rw [Finset.insert_eq_of_mem hp, ← Finset.mul_prod_erase (s.image p) φ hp, ← mul_assoc,
          (hφ (p a)).eq]
      · rw [Finset.prod_insert hp]
  rw [himg Finset.univ]
  by_cases hx : x₀ ∈ Finset.univ.image p
  · rw [Finset.insert_eq_of_mem hx, ← Finset.mul_prod_erase (Finset.univ.image p) φ hx,
      ← mul_assoc, (hφ x₀).eq]
  · rw [Finset.prod_insert hx]

private lemma kSpectrumRFun_eq_prod_shiftOrbitSet_of_idempotent {G : Type*} [Group G]
    [DecidableEq G] (k d : ℕ) (hk : 2 ≤ k) {f : G → Fin d → ℂ}
    (hf : ∀ g i, IsIdempotentElem (f g i)) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d)
    (g : G) :
    kSpectrumRFun k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) g =
      ∏ x ∈ shiftOrbitSet k d hk Gtuple I, f (g * x.1) x.2 := by
  rw [kSpectrumRFun_apply, shiftOrbitSet_def]
  nth_rw 1 [← mul_one g]
  exact prod_univ_insert_eq_prod_image_of_idempotent
    (fun x : G × Fin d ↦ hf (g * x.1) x.2)
    (fun l : Fin (k - 2) ↦ (Gtuple l, I ⟨l.1, by omega⟩))
    (1, I ⟨k - 2, by omega⟩)

private lemma kSpectrumRFun_eq_of_range_eq_of_idempotent {G : Type*} [Group G]
    (k₁ k₂ d : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {f : G → Fin d → ℂ}
    (hf : ∀ g i, IsIdempotentElem (f g i))
    (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hrange :
      (insert (1, I₁ ⟨k₁ - 2, by omega⟩)
        (Set.range fun l : Fin (k₁ - 2) ↦ (G₁ l, I₁ ⟨l.1, by omega⟩)) : Set (G × Fin d)) =
      insert (1, I₂ ⟨k₂ - 2, by omega⟩)
        (Set.range fun l : Fin (k₂ - 2) ↦ (G₂ l, I₂ ⟨l.1, by omega⟩)))
    (g : G) :
    kSpectrumRFun k₁ d hk₁ f G₁ (fun l ↦ I₁ ⟨l.1, by omega⟩) g =
      kSpectrumRFun k₂ d hk₂ f G₂ (fun l ↦ I₂ ⟨l.1, by omega⟩) g := by
  classical
  have hfinset : shiftOrbitSet k₁ d hk₁ G₁ I₁ = shiftOrbitSet k₂ d hk₂ G₂ I₂ :=
    Finset.coe_injective (by
      simpa only [shiftOrbitSet_def, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
        Set.image_univ] using hrange)
  rw [kSpectrumRFun_eq_prod_shiftOrbitSet_of_idempotent k₁ d hk₁ hf G₁ I₁ g,
    kSpectrumRFun_eq_prod_shiftOrbitSet_of_idempotent k₂ d hk₂ hf G₂ I₂ g, hfinset]

/-- Idempotent-range invariance of `kSpectrum`: for idempotent-valued multi-orbit signals,
`kSpectrum` depends only on the final orbit index and the visited `(shift, orbit)` set. -/
theorem kSpectrum_eq_of_range_eq_of_idempotent {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (k₁ k₂ d : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {f : G → Fin d → ℂ}
    (hf : ∀ g i, IsIdempotentElem (f g i))
    (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hlast : I₁ ⟨k₁ - 1, by omega⟩ = I₂ ⟨k₂ - 1, by omega⟩)
    (hrange :
      (insert (1, I₁ ⟨k₁ - 2, by omega⟩)
        (Set.range fun l : Fin (k₁ - 2) ↦ (G₁ l, I₁ ⟨l.1, by omega⟩)) : Set (G × Fin d)) =
      insert (1, I₂ ⟨k₂ - 2, by omega⟩)
        (Set.range fun l : Fin (k₂ - 2) ↦ (G₂ l, I₂ ⟨l.1, by omega⟩)))
    (ρ : Representation ℂ G V) :
    kSpectrum k₁ d hk₁ f G₁ ρ I₁ = kSpectrum k₂ d hk₂ f G₂ ρ I₂ :=
  kSpectrum_congr_rfun hk₁ hk₂ f G₁ G₂ I₁ I₂ hlast
    (kSpectrumRFun_eq_of_range_eq_of_idempotent k₁ k₂ d hk₁ hk₂ hf G₁ G₂ I₁ I₂ hrange) ρ

/-- Idempotent-range invariance of `reducedKSpectrum`. -/
theorem reducedKSpectrum_eq_of_range_eq_of_idempotent {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (k₁ k₂ d : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {f : G → Fin d → ℂ}
    (hf : ∀ g i, IsIdempotentElem (f g i))
    (G₁ : Fin (k₁ - 2) → G) (G₂ : Fin (k₂ - 2) → G)
    (I₁ : Fin k₁ → Fin d) (I₂ : Fin k₂ → Fin d)
    (hlast : I₁ ⟨k₁ - 1, by omega⟩ = I₂ ⟨k₂ - 1, by omega⟩)
    (hrange :
      (insert (1, I₁ ⟨k₁ - 2, by omega⟩)
        (Set.range fun l : Fin (k₁ - 2) ↦ (G₁ l, I₁ ⟨l.1, by omega⟩)) : Set (G × Fin d)) =
      insert (1, I₂ ⟨k₂ - 2, by omega⟩)
        (Set.range fun l : Fin (k₂ - 2) ↦ (G₂ l, I₂ ⟨l.1, by omega⟩)))
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] :
    reducedKSpectrum k₁ d hk₁ f G₁ ρ H I₁ = reducedKSpectrum k₂ d hk₂ f G₂ ρ H I₂ :=
  reducedKSpectrum_congr_rfun hk₁ hk₂ f G₁ G₂ I₁ I₂ hlast
    (kSpectrumRFun_eq_of_range_eq_of_idempotent k₁ k₂ d hk₁ hk₂ hf G₁ G₂ I₁ I₂ hrange) ρ H

private lemma isIdempotentElem_of_eq_zero_or_one {z : ℂ} (hz : z = 0 ∨ z = 1) :
    IsIdempotentElem z := by
  rcases hz with rfl | rfl <;> simp [IsIdempotentElem]

private lemma range_insertNth_singleOrbit {G : Type*} [One G] (k : ℕ) (hk : 3 ≤ k)
    (Gbase : Fin (k - 3) → G) (p : Fin ((k - 3) + 1)) (g : G)
    (hg : g = 1 ∨ g ∈ Set.range Gbase) :
    (insert (1, (0 : Fin 1))
      (Set.range fun l : Fin (k - 2) ↦
        (Fin.insertNth (α := fun _ ↦ G) p g Gbase (finCongr (by omega : k - 2 = (k - 3) + 1) l),
          (0 : Fin 1))) : Set (G × Fin 1)) =
      insert (1, (0 : Fin 1))
        (Set.range fun l : Fin ((k - 1) - 2) ↦
          (Gbase (finCongr (by omega : (k - 1) - 2 = k - 3) l), (0 : Fin 1))) := by
  let e₁ : Fin (k - 2) ≃ Fin ((k - 3) + 1) := finCongr (by omega)
  let e₂ : Fin ((k - 1) - 2) ≃ Fin (k - 3) := finCongr (by omega)
  have hr1 : (Set.range fun l : Fin (k - 2) ↦
      (Fin.insertNth (α := fun _ ↦ G) p g Gbase (e₁ l), (0 : Fin 1))) =
      (fun x ↦ (x, (0 : Fin 1))) '' insert g (Set.range Gbase) := by
    ext ⟨x, y⟩
    rw [Subsingleton.elim y 0]
    simp only [Set.mem_range, Prod.mk.injEq, and_true, Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨l, rfl⟩
      have hmem : Fin.insertNth (α := fun _ ↦ G) p g Gbase (e₁ l) ∈
          Set.range (Fin.insertNth (α := fun _ ↦ G) p g Gbase) := ⟨_, rfl⟩
      rw [Fin.range_insertNth] at hmem
      exact ⟨_, hmem, rfl⟩
    · rintro ⟨x', hx', rfl⟩
      have hmem : x' ∈ Set.range (Fin.insertNth (α := fun _ ↦ G) p g Gbase) := by
        rwa [Fin.range_insertNth]
      obtain ⟨m, rfl⟩ := hmem
      exact ⟨e₁.symm m, by simp⟩
  have hr2 : (Set.range fun l : Fin ((k - 1) - 2) ↦ (Gbase (e₂ l), (0 : Fin 1))) =
      (fun x ↦ (x, (0 : Fin 1))) '' Set.range Gbase := by
    ext ⟨x, y⟩
    rw [Subsingleton.elim y 0]
    simp only [Set.mem_range, Prod.mk.injEq, and_true, Set.mem_image]
    exact ⟨fun ⟨l, hl⟩ ↦ ⟨_, ⟨_, hl⟩, rfl⟩,
      fun ⟨_, ⟨m, hm⟩, hx⟩ ↦ ⟨e₂.symm m, by simp [hm, hx]⟩⟩
  change (insert (1, (0 : Fin 1))
      (Set.range fun l : Fin (k - 2) ↦
        (Fin.insertNth (α := fun _ ↦ G) p g Gbase (e₁ l), (0 : Fin 1))) :
      Set (G × Fin 1)) =
    insert (1, (0 : Fin 1)) (Set.range fun l : Fin ((k - 1) - 2) ↦ (Gbase (e₂ l), (0 : Fin 1)))
  rw [hr1, hr2, Set.image_insert_eq, Set.insert_comm]
  rcases hg with rfl | ⟨m, rfl⟩
  · exact Set.insert_eq_of_mem (Or.inl rfl)
  · exact Set.insert_eq_of_mem (Or.inr ⟨Gbase m, ⟨m, rfl⟩, rfl⟩)

/-- Element distinctness at arbitrary insertion position (`Fin.insertNth`) for `{0, 1}`-valued
functions on $S_n$ ($k \ge 3$): inserting `1` or any element already present in `Gbase` leaves
`kSpectrum` unchanged relative to order $k - 1$. -/
theorem element_distinctness_insertNth_kSpectrum {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 3 ≤ k)
    {f : Perm (Fin n) → ℂ} (hf : ∀ σ, f σ = 0 ∨ f σ = 1)
    (Gbase : Fin (k - 3) → Perm (Fin n)) (p : Fin ((k - 3) + 1)) (g : Perm (Fin n))
    (hg : g = 1 ∨ g ∈ Set.range Gbase) (ρ : Representation ℂ (Perm (Fin n)) V) :
    kSpectrum k 1 (by omega) (fun σ _ ↦ f σ)
        (Fin.insertNth (α := fun _ ↦ Perm (Fin n)) p g Gbase ∘
          finCongr (by omega : k - 2 = (k - 3) + 1)) ρ (fun _ ↦ 0) =
      kSpectrum (k - 1) 1 (by omega) (fun σ _ ↦ f σ)
        (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) ρ (fun _ ↦ 0) :=
  kSpectrum_eq_of_range_eq_of_idempotent k (k - 1) 1 (by omega) (by omega)
    (fun σ _ ↦ isIdempotentElem_of_eq_zero_or_one (hf σ))
    (Fin.insertNth (α := fun _ ↦ Perm (Fin n)) p g Gbase ∘
      finCongr (by omega : k - 2 = (k - 3) + 1))
    (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) (fun _ ↦ 0) (fun _ ↦ 0) rfl
    (range_insertNth_singleOrbit k hk Gbase p g hg) ρ

/-- Element distinctness at arbitrary insertion position for `reducedKSpectrum` ($k \ge 3$). -/
theorem element_distinctness_insertNth_reducedKSpectrum {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (k : ℕ) (hk : 3 ≤ k) {f : Perm (Fin n) → ℂ} (hf : ∀ σ, f σ = 0 ∨ f σ = 1)
    (Gbase : Fin (k - 3) → Perm (Fin n)) (p : Fin ((k - 3) + 1)) (g : Perm (Fin n))
    (hg : g = 1 ∨ g ∈ Set.range Gbase) (ρ : Representation ℂ (Perm (Fin n)) V)
    (H : Subgroup (Perm (Fin n))) [Fintype H] :
    reducedKSpectrum k 1 (by omega) (fun σ _ ↦ f σ)
        (Fin.insertNth (α := fun _ ↦ Perm (Fin n)) p g Gbase ∘
          finCongr (by omega : k - 2 = (k - 3) + 1)) ρ H (fun _ ↦ 0) =
      reducedKSpectrum (k - 1) 1 (by omega) (fun σ _ ↦ f σ)
        (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) ρ H (fun _ ↦ 0) :=
  reducedKSpectrum_eq_of_range_eq_of_idempotent k (k - 1) 1 (by omega) (by omega)
    (fun σ _ ↦ isIdempotentElem_of_eq_zero_or_one (hf σ))
    (Fin.insertNth (α := fun _ ↦ Perm (Fin n)) p g Gbase ∘
      finCongr (by omega : k - 2 = (k - 3) + 1))
    (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) (fun _ ↦ 0) (fun _ ↦ 0) rfl
    (range_insertNth_singleOrbit k hk Gbase p g hg) ρ H

/-- Element distinctness for `{0, 1}`-valued functions on $S_n$ ($k \ge 4$): appending an
element `Gbase m` already in `Gbase` to form `Gext` yields the exact same `kSpectrum` as
`Gbase` at order $k - 1$. -/
theorem element_distinctness_kSpectrum {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 4 ≤ k)
    {f : Perm (Fin n) → ℂ} (hf : ∀ σ, f σ = 0 ∨ f σ = 1)
    (Gbase : Fin (k - 3) → Perm (Fin n)) (m : Fin (k - 3))
    (ρ : Representation ℂ (Perm (Fin n)) V) :
    kSpectrum k 1 (by omega) (fun σ _ ↦ f σ)
        (Fin.snoc Gbase (Gbase m) ∘ finCongr (by omega : k - 2 = (k - 3) + 1)) ρ (fun _ ↦ 0) =
      kSpectrum (k - 1) 1 (by omega) (fun σ _ ↦ f σ)
        (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) ρ (fun _ ↦ 0) := by
  have hsnoc : Fin.snoc Gbase (Gbase m) =
      Fin.insertNth (α := fun _ ↦ Perm (Fin n)) (Fin.last (k - 3)) (Gbase m) Gbase :=
    funext fun i ↦ by simp
  rw [hsnoc]
  exact element_distinctness_insertNth_kSpectrum k (by omega) hf Gbase
    (Fin.last (k - 3)) (Gbase m) (Or.inr ⟨m, rfl⟩) ρ

/-- Element distinctness for `reducedKSpectrum` ($k \ge 4$). -/
theorem element_distinctness_reducedKSpectrum {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 4 ≤ k)
    {f : Perm (Fin n) → ℂ} (hf : ∀ σ, f σ = 0 ∨ f σ = 1)
    (Gbase : Fin (k - 3) → Perm (Fin n)) (m : Fin (k - 3))
    (ρ : Representation ℂ (Perm (Fin n)) V) (H : Subgroup (Perm (Fin n))) [Fintype H] :
    reducedKSpectrum k 1 (by omega) (fun σ _ ↦ f σ)
        (Fin.snoc Gbase (Gbase m) ∘ finCongr (by omega : k - 2 = (k - 3) + 1)) ρ H
        (fun _ ↦ 0) =
      reducedKSpectrum (k - 1) 1 (by omega) (fun σ _ ↦ f σ)
        (Gbase ∘ finCongr (by omega : (k - 1) - 2 = k - 3)) ρ H (fun _ ↦ 0) := by
  have hsnoc : Fin.snoc Gbase (Gbase m) =
      Fin.insertNth (α := fun _ ↦ Perm (Fin n)) (Fin.last (k - 3)) (Gbase m) Gbase :=
    funext fun i ↦ by simp
  rw [hsnoc]
  exact element_distinctness_insertNth_reducedKSpectrum k (by omega) hf Gbase
    (Fin.last (k - 3)) (Gbase m) (Or.inr ⟨m, rfl⟩) ρ H

/-- Extension of a shift-index permutation `e : Fin (k - 2) ≃ Fin (k - 2)` to `Fin k → Fin k`
fixing the final two orbit coordinates. -/
def permIndex (k : ℕ) (e : Fin (k - 2) ≃ Fin (k - 2)) (m : Fin k) : Fin k :=
  if hm : m.1 < k - 2 then ⟨(e ⟨m.1, hm⟩).1, by omega⟩ else m

theorem permIndex_def (k : ℕ) (e : Fin (k - 2) ≃ Fin (k - 2)) :
    permIndex k e = fun m ↦ if hm : m.1 < k - 2 then ⟨(e ⟨m.1, hm⟩).1, by omega⟩ else m :=
  (rfl)

@[simp, grind =]
theorem permIndex_apply (k : ℕ) (e : Fin (k - 2) ≃ Fin (k - 2)) (m : Fin k) :
    permIndex k e m =
      if hm : m.1 < k - 2 then ⟨(e ⟨m.1, hm⟩).1, by omega⟩ else m := (rfl)

private lemma kSpectrumRFun_comp_equiv {G : Type*} [Group G] (k d : ℕ) (hk : 2 ≤ k)
    (f : G → Fin d → ℂ) (Gtuple : Fin (k - 2) → G) (I : Fin k → Fin d)
    (e : Fin (k - 2) ≃ Fin (k - 2)) (g : G) :
    kSpectrumRFun k d hk f (Gtuple ∘ e) (fun l ↦ (I ∘ permIndex k e) ⟨l.1, by omega⟩) g =
      kSpectrumRFun k d hk f Gtuple (fun l ↦ I ⟨l.1, by omega⟩) g := by
  rw [kSpectrumRFun_apply, kSpectrumRFun_apply]
  have hpen : (I ∘ permIndex k e) ⟨k - 2, by omega⟩ = I ⟨k - 2, by omega⟩ := by
    simp [permIndex_apply]
  rw [hpen]; congr 1
  refine Fintype.prod_equiv e _ _ fun l ↦ ?_
  simp only [Function.comp_apply, permIndex_apply, l.isLt, ↓reduceDIte, Fin.eta]

/-- Permutation invariance of `kSpectrum` and `reducedKSpectrum` under simultaneous
reordering of the $k - 2$ shift elements and corresponding orbit indices. -/
theorem element_ordering_perm {G V : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (k d : ℕ) (hk : 2 ≤ k) (f : G → Fin d → ℂ) (Gtuple : Fin (k - 2) → G)
    (I : Fin k → Fin d) (e : Fin (k - 2) ≃ Fin (k - 2))
    (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H] :
    kSpectrum k d hk f (Gtuple ∘ e) ρ (I ∘ permIndex k e) =
        kSpectrum k d hk f Gtuple ρ I ∧
      reducedKSpectrum k d hk f (Gtuple ∘ e) ρ H (I ∘ permIndex k e) =
        reducedKSpectrum k d hk f Gtuple ρ H I :=
  ⟨kSpectrum_congr_rfun hk hk f (Gtuple ∘ e) Gtuple (I ∘ permIndex k e) I
    (by simp [permIndex_apply, show ¬ (k - 1 < k - 2) by omega])
    (kSpectrumRFun_comp_equiv k d hk f Gtuple I e) ρ,
   reducedKSpectrum_congr_rfun hk hk f (Gtuple ∘ e) Gtuple (I ∘ permIndex k e) I
    (by simp [permIndex_apply, show ¬ (k - 1 < k - 2) by omega])
    (kSpectrumRFun_comp_equiv k d hk f Gtuple I e) ρ H⟩

/-- Multiset invariance of single-orbit `kSpectrum` and `reducedKSpectrum`: if `G₁` and `G₂`
have the same multiset of shift elements (`Multiset.ofFn G₁ = Multiset.ofFn G₂`), then
`kSpectrum` and `reducedKSpectrum` coincide for arbitrary complex-valued `f`. -/
theorem element_ordering_multiset {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → ℂ) {G₁ G₂ : Fin (k - 2) → Perm (Fin n)}
    (hmult : (List.ofFn G₁ : Multiset (Perm (Fin n))) = List.ofFn G₂)
    (ρ : Representation ℂ (Perm (Fin n)) V) (H : Subgroup (Perm (Fin n))) [Fintype H] :
    kSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ (fun _ ↦ 0) =
        kSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ (fun _ ↦ 0) ∧
      reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ H (fun _ ↦ 0) =
        reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ H (fun _ ↦ 0) := by
  have hr : ∀ g : Perm (Fin n),
      kSpectrumRFun k 1 hk (fun σ _ ↦ f σ) G₁ (fun _ ↦ 0) g =
        kSpectrumRFun k 1 hk (fun σ _ ↦ f σ) G₂ (fun _ ↦ 0) g := fun g ↦ by
    rw [kSpectrumRFun_apply, kSpectrumRFun_apply]; congr 1
    have hprod : ∀ Gtuple : Fin (k - 2) → Perm (Fin n),
        (∏ l : Fin (k - 2), f (g * Gtuple l)) =
          (((List.ofFn Gtuple : Multiset (Perm (Fin n))).map (fun s ↦ f (g * s)))).prod :=
      fun Gtuple ↦ by
        rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, Fin.prod_ofFn]; rfl
    rw [hprod G₁, hprod G₂, hmult]
  exact ⟨kSpectrum_congr_rfun hk hk _ G₁ G₂ _ _ rfl hr ρ,
    reducedKSpectrum_congr_rfun hk hk _ G₁ G₂ _ _ rfl hr ρ H⟩

/-- Duplicate-free set invariance of single-orbit `kSpectrum` and `reducedKSpectrum`: for
injective tuples `G₁, G₂` with `Set.range G₁ = Set.range G₂`, `kSpectrum` and
`reducedKSpectrum` agree for every complex-valued `f : Perm (Fin n) → ℂ`. -/
theorem element_ordering_set_of_injective {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 2 ≤ k)
    (f : Perm (Fin n) → ℂ) {G₁ G₂ : Fin (k - 2) → Perm (Fin n)}
    (hG₁ : Function.Injective G₁) (hG₂ : Function.Injective G₂)
    (hrange : Set.range G₁ = Set.range G₂)
    (ρ : Representation ℂ (Perm (Fin n)) V) (H : Subgroup (Perm (Fin n))) [Fintype H] :
    kSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ (fun _ ↦ 0) =
        kSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ (fun _ ↦ 0) ∧
      reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ H (fun _ ↦ 0) =
        reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ H (fun _ ↦ 0) := by
  have himg : Finset.univ.image G₁ = Finset.univ.image G₂ :=
    Finset.coe_injective (by simp [hrange])
  have hr : ∀ g : Perm (Fin n),
      kSpectrumRFun k 1 hk (fun σ _ ↦ f σ) G₁ (fun _ ↦ 0) g =
        kSpectrumRFun k 1 hk (fun σ _ ↦ f σ) G₂ (fun _ ↦ 0) g := fun g ↦ by
    rw [kSpectrumRFun_apply, kSpectrumRFun_apply]; congr 1
    rw [← Finset.prod_image (f := fun s ↦ f (g * s)) (fun _ _ _ _ h ↦ hG₁ h), himg,
      Finset.prod_image (f := fun s ↦ f (g * s)) (fun _ _ _ _ h ↦ hG₂ h)]
  exact ⟨kSpectrum_congr_rfun hk hk _ G₁ G₂ _ _ rfl hr ρ,
    reducedKSpectrum_congr_rfun hk hk _ G₁ G₂ _ _ rfl hr ρ H⟩

/-- Boolean set invariance of single-orbit `kSpectrum` and `reducedKSpectrum`: for `{0, 1}`
signals, `Set.range G₁ = Set.range G₂` implies equality even with arbitrary multiplicities. -/
theorem element_ordering_set_of_bool {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (k : ℕ) (hk : 2 ≤ k)
    {f : Perm (Fin n) → ℂ} (hf : ∀ σ, f σ = 0 ∨ f σ = 1)
    {G₁ G₂ : Fin (k - 2) → Perm (Fin n)} (hrange : Set.range G₁ = Set.range G₂)
    (ρ : Representation ℂ (Perm (Fin n)) V) (H : Subgroup (Perm (Fin n))) [Fintype H] :
    kSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ (fun _ ↦ 0) =
        kSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ (fun _ ↦ 0) ∧
      reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₁ ρ H (fun _ ↦ 0) =
        reducedKSpectrum k 1 hk (fun σ _ ↦ f σ) G₂ ρ H (fun _ ↦ 0) := by
  have hrPair :
      (insert (1, (0 : Fin 1)) (Set.range fun l : Fin (k - 2) ↦ (G₁ l, (0 : Fin 1))) :
          Set (Perm (Fin n) × Fin 1)) =
        insert (1, (0 : Fin 1)) (Set.range fun l : Fin (k - 2) ↦ (G₂ l, (0 : Fin 1))) := by
    congr 1; ext ⟨x, y⟩; rw [Subsingleton.elim y 0]
    simpa [Prod.mk.injEq] using Set.ext_iff.mp hrange x
  exact ⟨kSpectrum_eq_of_range_eq_of_idempotent k k 1 hk hk
      (fun σ _ ↦ isIdempotentElem_of_eq_zero_or_one (hf σ)) G₁ G₂ _ _ rfl hrPair ρ,
    reducedKSpectrum_eq_of_range_eq_of_idempotent k k 1 hk hk
      (fun σ _ ↦ isIdempotentElem_of_eq_zero_or_one (hf σ)) G₁ G₂ _ _ rfl hrPair ρ H⟩

private def witnessEdgeWeight₁ (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 1 then -1
  else if i = 1 ∧ j = 0 then -1
  else if i = 0 ∧ j = 2 then -1
  else if i = 1 ∧ j = 2 then -1
  else if i = 2 ∧ j = 1 then 1
  else 0

private def witnessEdgeWeight₂ (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 1 then -1
  else if i = 1 ∧ j = 0 then -1
  else if i = 0 ∧ j = 2 then -1
  else if i = 2 ∧ j = 0 then 1
  else if i = 2 ∧ j = 1 then 1
  else 0

private lemma s3_hermitian5_int_eq_g1 :
    let z₁ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 0).1 (g 1).1
    let z₂ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 0).1 (g 1).1
    let G₁ : Fin 3 → Perm (Fin 3) := ![1, 1, swap 0 1]
    ∀ s : Perm (Fin 3),
      (∑ g : Perm (Fin 3), z₁ g * (∏ l : Fin 3, z₁ (g * G₁ l)) * z₁ (g * s)) =
        ∑ g : Perm (Fin 3), z₂ g * (∏ l : Fin 3, z₂ (g * G₁ l)) * z₂ (g * s) := by
  decide

private lemma s3_hermitian5_int_ne_g2 :
    let z₁ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 0).1 (g 1).1
    let z₂ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 0).1 (g 1).1
    let G₂ : Fin 3 → Perm (Fin 3) := ![1, swap 0 1, swap 0 1]
    (∑ s : Perm (Fin 3), ∑ g : Perm (Fin 3),
        z₁ g * (∏ l : Fin 3, z₁ (g * G₂ l)) * z₁ (g * s)) ≠
      ∑ s : Perm (Fin 3), ∑ g : Perm (Fin 3),
        z₂ g * (∏ l : Fin 3, z₂ (g * G₂ l)) * z₂ (g * s) := by
  decide

private lemma hermitianKCorrelation_five_int {n : ℕ} (z : Perm (Fin n) → ℤ)
    (Gtuple : Fin 3 → Perm (Fin n)) (s : Perm (Fin n)) (I : Fin 5 → Fin 1) :
    hermitianKCorrelation 5 1 (by decide) (fun g _ ↦ (z g : ℂ))
        (Fin.snoc Gtuple s ∘ finCongr (by decide : 5 - 1 = 3 + 1)) I =
      (Fintype.card (Perm (Fin n)) : ℂ)⁻¹ *
        ((∑ g : Perm (Fin n), z g * (∏ l : Fin 3, z (g * Gtuple l)) * z (g * s) : ℤ) : ℂ) := by
  rw [hermitianKCorrelation_def, Int.cast_sum]; congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hlast : (Fin.snoc Gtuple s : Fin 4 → Perm (Fin n))
      (finCongr (by decide : 5 - 1 = 3 + 1) ⟨5 - 2, by decide⟩) = s := by
    rw [show finCongr (by decide : 5 - 1 = 3 + 1) ⟨5 - 2, by decide⟩ = Fin.last 3 from rfl,
      Fin.snoc_last]
  have hprod : (∏ l : Fin 3, (z (g * (Fin.snoc Gtuple s : Fin 4 → Perm (Fin n))
      (finCongr (by decide : 5 - 1 = 3 + 1) ⟨l.1, by omega⟩)) : ℂ)) =
      ∏ l : Fin 3, (z (g * Gtuple l) : ℂ) :=
    Finset.prod_congr rfl fun l _ ↦ by
      rw [show finCongr (by decide : 5 - 1 = 3 + 1) ⟨l.1, by omega⟩ = l.castSucc from rfl,
        Fin.snoc_castSucc]
  simp only [Function.comp_apply, hlast, hprod, star_mul, star_prod, star_intCast,
    Int.cast_mul, Int.cast_prod]
  ring

/-- Counterexample to duplicate-insensitive set invariance on $S_3$ ($k = 5$): `G₁` and `G₂`
have the exact same set of elements `{1, swap 0 1}`, and real-valued signals `f₁, f₂` have
identical $5$-Spectra at `G₁` across all irreps of $S_3$, yet distinct $5$-Spectra at `G₂` on
the trivial representation `(3)`. -/
theorem exists_same_set_kSpectrum_eq_yet_ne :
    let G₁ : Fin 3 → Perm (Fin 3) := ![1, 1, swap 0 1]
    let G₂ : Fin 3 → Perm (Fin 3) := ![1, swap 0 1, swap 0 1]
    Finset.univ.image G₁ = Finset.univ.image G₂ ∧
    ∃ f₁ f₂ : Perm (Fin 3) → Fin 1 → ℂ,
      (∀ g i, (f₁ g i).im = 0) ∧ (∀ g i, (f₂ g i).im = 0) ∧
      (∀ (lam : (3 : ℕ).Partition) (I : Fin 5 → Fin 1),
        kSpectrum 5 1 (by decide) f₁ G₁ lam.spechtUnitaryRep I =
          kSpectrum 5 1 (by decide) f₂ G₁ lam.spechtUnitaryRep I) ∧
      kSpectrum 5 1 (by decide) f₁ G₂ (Nat.Partition.indiscrete 3).spechtUnitaryRep
          (fun _ ↦ 0) ≠
        kSpectrum 5 1 (by decide) f₂ G₂ (Nat.Partition.indiscrete 3).spechtUnitaryRep
          (fun _ ↦ 0) := by
  let G₁ : Fin 3 → Perm (Fin 3) := ![1, 1, swap 0 1]
  let G₂ : Fin 3 → Perm (Fin 3) := ![1, swap 0 1, swap 0 1]
  have himg : Finset.univ.image G₁ = Finset.univ.image G₂ := by decide
  let z₁ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 0).1 (g 1).1
  let z₂ : Perm (Fin 3) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 0).1 (g 1).1
  let f₁ : Perm (Fin 3) → Fin 1 → ℂ := fun g _ ↦ (z₁ g : ℂ)
  let f₂ : Perm (Fin 3) → Fin 1 → ℂ := fun g _ ↦ (z₂ g : ℂ)
  refine ⟨himg, f₁, f₂, fun _ _ ↦ Complex.intCast_im _, fun _ _ ↦ Complex.intCast_im _,
    fun lam I ↦ ?_, fun heq ↦ ?_⟩
  · rw [kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) f₁ G₁
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) f₂ G₁
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I]
    refine congrArg (normalizedFourierTransform · lam.spechtUnitaryRep) (funext fun s ↦ ?_)
    rw [hermitianKCorrelation_five_int z₁ G₁ s I, hermitianKCorrelation_five_int z₂ G₁ s I,
      s3_hermitian5_int_eq_g1 s]
  · have htr := congrArg (LinearMap.trace ℂ _) heq
    rw [kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) f₁ G₂
        _ (Nat.Partition.spechtUnitaryRep_isUnitary _) _,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) f₂ G₂
        _ (Nat.Partition.spechtUnitaryRep_isUnitary _) _,
      trace_normalizedFourierTransform_indiscrete,
      trace_normalizedFourierTransform_indiscrete] at htr
    change (Fintype.card (Perm (Fin 3)) : ℂ)⁻¹ *
        ∑ s, hermitianKCorrelation 5 1 (by decide) (fun g _ ↦ (z₁ g : ℂ))
          (Fin.snoc G₂ s ∘ finCongr (by decide : 5 - 1 = 3 + 1)) (fun _ ↦ 0) =
      (Fintype.card (Perm (Fin 3)) : ℂ)⁻¹ *
        ∑ s, hermitianKCorrelation 5 1 (by decide) (fun g _ ↦ (z₂ g : ℂ))
          (Fin.snoc G₂ s ∘ finCongr (by decide : 5 - 1 = 3 + 1)) (fun _ ↦ 0) at htr
    simp_rw [hermitianKCorrelation_five_int, ← Finset.mul_sum, ← Int.cast_sum] at htr
    have hc0 : (Fintype.card (Perm (Fin 3)) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum := Int.cast_injective (mul_left_cancel₀ hc0 (mul_left_cancel₀ hc0 htr))
    exact s3_hermitian5_int_ne_g2 hsum

private lemma s4_hermitian5_int_eq_g1 :
    let z₁ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 3).1 (g 2).1
    let z₂ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 3).1 (g 2).1
    let G₁ : Fin 3 → Perm (Fin 4) := ![1, 1, swap 2 3]
    ∀ s : Perm (Fin 4),
      (∑ g : Perm (Fin 4), z₁ g * (∏ l : Fin 3, z₁ (g * G₁ l)) * z₁ (g * s)) =
        ∑ g : Perm (Fin 4), z₂ g * (∏ l : Fin 3, z₂ (g * G₁ l)) * z₂ (g * s) := by
  decide

private lemma s4_hermitian5_int_ne_g2 :
    let z₁ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 3).1 (g 2).1
    let z₂ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 3).1 (g 2).1
    let G₂ : Fin 3 → Perm (Fin 4) := ![1, swap 2 3, swap 2 3]
    (∑ s : Perm (Fin 4), ∑ g : Perm (Fin 4),
        z₁ g * (∏ l : Fin 3, z₁ (g * G₂ l)) * z₁ (g * s)) ≠
      ∑ s : Perm (Fin 4), ∑ g : Perm (Fin 4),
        z₂ g * (∏ l : Fin 3, z₂ (g * G₂ l)) * z₂ (g * s) := by
  decide

/-- Loopless $4$-vertex real-weighted graph counterexample to duplicate-insensitive set
invariance ($k = 5$): `G₁ = ![1, 1, swap 2 3]` and `G₂ = ![1, swap 2 3, swap 2 3]` have equal
underlying sets, and the right-`finTwoLastStabilizer 4`-invariant graph functions of two
loopless real-weighted graphs agree on `kSpectrum 5` at `G₁` across all irreps of $S_4$ while
differing at `G₂` on `(4)`. -/
theorem exists_same_set_loopless_graph_kSpectrum_eq_yet_ne :
    let G₁ : Fin 3 → Perm (Fin 4) := ![1, 1, swap 2 3]
    let G₂ : Fin 3 → Perm (Fin 4) := ![1, swap 2 3, swap 2 3]
    Finset.univ.image G₁ = Finset.univ.image G₂ ∧
    ∃ A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ,
      IsLoopless A₁ ∧ IsLoopless A₂ ∧
      let f₁ : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A₁ g
      let f₂ : Perm (Fin 4) → Fin 1 → ℂ := fun g _ ↦ graphFunction (by decide) A₂ g
      IsRightTwoLastInvariant f₁ ∧ IsRightTwoLastInvariant f₂ ∧
      (∀ (lam : (4 : ℕ).Partition) (I : Fin 5 → Fin 1),
        kSpectrum 5 1 (by decide) f₁ G₁ lam.spechtUnitaryRep I =
          kSpectrum 5 1 (by decide) f₂ G₁ lam.spechtUnitaryRep I) ∧
      kSpectrum 5 1 (by decide) f₁ G₂ (Nat.Partition.indiscrete 4).spechtUnitaryRep
          (fun _ ↦ 0) ≠
        kSpectrum 5 1 (by decide) f₂ G₂ (Nat.Partition.indiscrete 4).spechtUnitaryRep
          (fun _ ↦ 0) := by
  let G₁ : Fin 3 → Perm (Fin 4) := ![1, 1, swap 2 3]
  let G₂ : Fin 3 → Perm (Fin 4) := ![1, swap 2 3, swap 2 3]
  have himg : Finset.univ.image G₁ = Finset.univ.image G₂ := by decide
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ (witnessEdgeWeight₁ i.1 j.1 : ℂ)
  let A₂ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ (witnessEdgeWeight₂ i.1 j.1 : ℂ)
  have hloop₁ : IsLoopless A₁ := isLoopless_iff.mpr fun i ↦ by
    fin_cases i <;> simp [A₁, witnessEdgeWeight₁]
  have hloop₂ : IsLoopless A₂ := isLoopless_iff.mpr fun i ↦ by
    fin_cases i <;> simp [A₂, witnessEdgeWeight₂]
  let z₁ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₁ (g 3).1 (g 2).1
  let z₂ : Perm (Fin 4) → ℤ := fun g ↦ witnessEdgeWeight₂ (g 3).1 (g 2).1
  have hf₁_eq : (fun g (_ : Fin 1) ↦ graphFunction (by decide) A₁ g) =
      fun g _ ↦ (z₁ g : ℂ) := by
    ext g _; simp [graphFunction_apply, A₁, z₁]
  have hf₂_eq : (fun g (_ : Fin 1) ↦ graphFunction (by decide) A₂ g) =
      fun g _ ↦ (z₂ g : ℂ) := by
    ext g _; simp [graphFunction_apply, A₂, z₂]
  refine ⟨himg, A₁, A₂, hloop₁, hloop₂,
    isRightTwoLastInvariant_pi_iff.mpr fun _ ↦ isRightTwoLastInvariant_graphFunction _ A₁,
    isRightTwoLastInvariant_pi_iff.mpr fun _ ↦ isRightTwoLastInvariant_graphFunction _ A₂,
    fun lam I ↦ ?_, fun heq ↦ ?_⟩
  · rw [hf₁_eq, hf₂_eq,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) _ G₁
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) _ G₁
        lam.spechtUnitaryRep (Nat.Partition.spechtUnitaryRep_isUnitary lam) I]
    refine congrArg (normalizedFourierTransform · lam.spechtUnitaryRep) (funext fun s ↦ ?_)
    exact (hermitianKCorrelation_five_int z₁ G₁ s I).trans
      ((congrArg _ (congrArg Int.cast (s4_hermitian5_int_eq_g1 s))).trans
        (hermitianKCorrelation_five_int z₂ G₁ s I).symm)
  · have htr := congrArg (LinearMap.trace ℂ _) heq
    rw [hf₁_eq, hf₂_eq,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) _ G₂
        _ (Nat.Partition.spechtUnitaryRep_isUnitary _) _,
      kSpectrum_eq_normalizedFourierTransform_hermitianKCorrelation 5 1 (by decide) _ G₂
        _ (Nat.Partition.spechtUnitaryRep_isUnitary _) _,
      trace_normalizedFourierTransform_indiscrete,
      trace_normalizedFourierTransform_indiscrete] at htr
    simp_rw [hermitianKCorrelation_five_int, ← Finset.mul_sum, ← Int.cast_sum] at htr
    have hc0 : (Fintype.card (Perm (Fin 4)) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum := Int.cast_injective (mul_left_cancel₀ hc0 (mul_left_cancel₀ hc0 htr))
    exact s4_hermitian5_int_ne_g2 hsum

end DistinctnessAndOrdering
end Papers.arxiv_2505_23609
