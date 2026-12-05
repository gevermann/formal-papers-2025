module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.ClosureLemma

/-!
# Orbit Uniqueness and Stage Invariants for the First Extension Lemma

This module formalizes the structural preliminaries for Section 4 Part 2 (`cantor_robinson.tex`,
lines 2546–3164) of Juvenal Murwanashyaka, *"A non-sequential arithmetical theory with pairing"*
(`arXiv:2509.15191v1`):

1. **Orbit uniqueness for $\mathcal{R}_m$ and $\mathcal{A}_n$** (`cantor_robinson.tex`,
   lines 2682–2757): `orbit_unique_rMap_aMap`, showing that each $\mathbb{Z}$-orbit under
   $\mathrm{S}^{\mathcal{M}}$ contains at most one element in the image of $\mathcal{R}_m$
   ($m \in \mathbb{Z}$) or $\mathcal{A}_n$ ($n \ge 2$).
2. **Stabilized base depth and stage invariants**: `ExtStage`, `exists_stable_base_depth`,
   `stable_base_step_down`.
3. **Closure-agreement claim** (`cantor_robinson.tex`, lines 3050–3164):
   `stage_eq_clLift_of_no_fresh`, proving that any stage image avoiding fresh constant rows agrees
   with the closure extension $L$ from `nthClosureLemma`.
4. **Fresh-row avoidance and one-step target construction**:
   `notMem_vUnion_image_of_orbit_gens`, `exists_orbit_rep_avoiding_shifted_rMap_aMap`, and
   `step_target_well_defined`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

/-! ### Orbit helpers and uniqueness of $\mathcal{R}_m / \mathcal{A}_n$ hits in an orbit -/

/-- The $\mathbb{Z}$-orbit $\{ (\mathrm{S}^{\mathcal{M}})^r w \mid r \in \mathbb{Z} \}$ of
`w : ↥TSet`. -/
@[expose] def tOrbit (w : ↥TSet) : Set ↥TSet :=
  {y : ↥TSet | ∃ r : ℤ, y = tSuccZ r w}

@[simp]
theorem mem_tOrbit_iff {w y : ↥TSet} : y ∈ tOrbit w ↔ ∃ r : ℤ, y = tSuccZ r w := by rfl

theorem mem_tOrbit_self (w : ↥TSet) : w ∈ tOrbit w :=
  ⟨0, (tSuccZ_zero w).symm⟩

theorem tSuccZ_mem_tOrbit (r : ℤ) (w : ↥TSet) : tSuccZ r w ∈ tOrbit w :=
  ⟨r, rfl⟩

theorem tOrbit_eq_of_mem {w y : ↥TSet} (hy : y ∈ tOrbit w) : tOrbit y = tOrbit w := by
  rcases hy with ⟨r, rfl⟩
  ext z
  simp only [mem_tOrbit_iff]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s + r, (tSuccZ_add s r w).symm⟩
  · rintro ⟨s, rfl⟩; exact ⟨s - r, by rw [← tSuccZ_add, sub_add_cancel]⟩

theorem tOrbit_dConst (n : ℕ) (m : ℤ) :
    tOrbit ⟨dConst n m, dConst_mem_TSet n m⟩ =
      {y : ↥TSet | ∃ r : ℤ, y.1 = dConst n r} := by
  ext y
  simp only [mem_tOrbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨m + r, by rw [tSuccZ_dConst]⟩
  · rintro ⟨r, hr⟩
    refine ⟨r - m, Subtype.ext ?_⟩
    rw [hr, tSuccZ_dConst, add_sub_cancel]

theorem tSuccZ_aMap_eq (r : ℤ) {n : ℕ} (hn : 2 ≤ n) (u : ↥TSet) :
    (tSuccZ r ⟨aMap n u.1, aMap_mem_TSet n u.2⟩).1 =
      bPair (aMap (n - 1) u.1) (tSuccZ r u).1 := by
  let a' : ↥TSet := ⟨aMap (n - 1) u.1, aMap_mem_TSet (n - 1) u.2⟩
  have heq : (⟨aMap n u.1, aMap_mem_TSet n u.2⟩ : ↥TSet) =
      ⟨bPair a'.1 u.1, bPair_mem_TSet a'.2 u.2⟩ :=
    Subtype.ext (aMap_eq_bPair hn u.1)
  rw [heq, tSuccZ_bPair]

theorem tSuccZ_rMap_eq (r m : ℤ) (u : ↥TSet) :
    (tSuccZ r ⟨rMap m u.1, rMap_mem_TSet m u.2⟩).1 =
      bPair (rMap (m - 1) u.1) (tSuccZ r u).1 := by
  let r' : ↥TSet := ⟨rMap (m - 1) u.1, rMap_mem_TSet (m - 1) u.2⟩
  have heq : (⟨rMap m u.1, rMap_mem_TSet m u.2⟩ : ↥TSet) =
      ⟨bPair r'.1 u.1, bPair_mem_TSet r'.2 u.2⟩ :=
    Subtype.ext (rMap_eq_bPair m u.1)
  rw [heq, tSuccZ_bPair]

theorem bPair_shift_unique_rMap_rMap {w u v : ↥TSet} {r s m₁ m₂ : ℤ}
    (h₁ : (tSuccZ r w).1 = rMap m₁ u.1) (h₂ : (tSuccZ s w).1 = rMap m₂ v.1) :
    r = s ∧ m₁ = m₂ ∧ u = v := by
  have hw₁ : w.1 = bPair (rMap (m₁ - 1) u.1) (tSuccZ (-r) u).1 := by
    have := tSuccZ_rMap_eq (-r) m₁ u
    have hshift : tSuccZ (-r) ⟨rMap m₁ u.1, rMap_mem_TSet m₁ u.2⟩ = w := by
      have heq : (⟨rMap m₁ u.1, rMap_mem_TSet m₁ u.2⟩ : ↥TSet) = tSuccZ r w := Subtype.ext h₁.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hw₂ : w.1 = bPair (rMap (m₂ - 1) v.1) (tSuccZ (-s) v).1 := by
    have := tSuccZ_rMap_eq (-s) m₂ v
    have hshift : tSuccZ (-s) ⟨rMap m₂ v.1, rMap_mem_TSet m₂ v.2⟩ = w := by
      have heq : (⟨rMap m₂ v.1, rMap_mem_TSet m₂ v.2⟩ : ↥TSet) = tSuccZ s w := Subtype.ext h₂.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hpair := hw₁.symm.trans hw₂
  rw [bPair_inj] at hpair
  by_cases hm : m₁ - 1 = m₂ - 1
  · have hm_eq : m₁ = m₂ := by omega
    subst hm_eq
    rw [rMap_inj] at hpair
    have huv : u = v := Subtype.ext hpair.1
    subst huv
    have hrs : -r = -s := tSuccZ_injective_exponent u (Subtype.ext hpair.2)
    exact ⟨by omega, rfl, rfl⟩
  · exact absurd hpair.1 (rMap_ne_rMap hm u.1 v.1)

theorem bPair_shift_unique_rMap_aMap {w u v : ↥TSet} {r s m : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (h₁ : (tSuccZ r w).1 = rMap m u.1) (h₂ : (tSuccZ s w).1 = aMap n v.1) : False := by
  have hw₁ : w.1 = bPair (rMap (m - 1) u.1) (tSuccZ (-r) u).1 := by
    have := tSuccZ_rMap_eq (-r) m u
    have hshift : tSuccZ (-r) ⟨rMap m u.1, rMap_mem_TSet m u.2⟩ = w := by
      have heq : (⟨rMap m u.1, rMap_mem_TSet m u.2⟩ : ↥TSet) = tSuccZ r w := Subtype.ext h₁.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hw₂ : w.1 = bPair (aMap (n - 1) v.1) (tSuccZ (-s) v).1 := by
    have := tSuccZ_aMap_eq (-s) hn v
    have hshift : tSuccZ (-s) ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ = w := by
      have heq : (⟨aMap n v.1, aMap_mem_TSet n v.2⟩ : ↥TSet) = tSuccZ s w := Subtype.ext h₂.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hpair := hw₁.symm.trans hw₂
  rw [bPair_inj] at hpair
  rcases Nat.lt_or_eq_of_le hn with hn3 | rfl
  · exact rMap_ne_aMap (m - 1) (by omega) u.1 v.1 hpair.1
  · rw [show (2 : ℕ) - 1 = 1 from rfl, aMap_one] at hpair
    have hvu : v = ⟨rMap (m - 1) u.1, rMap_mem_TSet (m - 1) u.2⟩ := Subtype.ext hpair.1.symm
    rw [hvu] at hpair
    have hshift := tSuccZ_rMap_eq (-s) (m - 1) u
    have h2' : (tSuccZ (-r) u).1 = bPair (rMap (m - 1 - 1) u.1) (tSuccZ (-s) u).1 :=
      hpair.2.trans hshift
    let p' : ↥TSet := ⟨rMap (m - 1 - 1) u.1, rMap_mem_TSet _ u.2⟩
    have h3 : tSuccZ r (tSuccZ (-r) u) =
        tSuccZ r ⟨bPair p'.1 (tSuccZ (-s) u).1, bPair_mem_TSet p'.2 (tSuccZ (-s) u).2⟩ :=
      congrArg (tSuccZ r) (Subtype.ext h2')
    rw [← tSuccZ_add, add_neg_cancel, tSuccZ_zero, tSuccZ_bPair] at h3
    have h4 : u.1 = bPair p'.1 (tSuccZ (r - s) u).1 := by
      simpa [← tSuccZ_add, sub_eq_add_neg] using congrArg Subtype.val h3
    have hlt : tPrec (tSuccZ (r - s) u) u := by
      have := tPrec_right_of_bPair p' (tSuccZ (r - s) u)
      rwa [show (⟨bPair p'.1 (tSuccZ (r - s) u).1, _⟩ : ↥TSet) = u from
        Subtype.ext h4.symm] at this
    have hself := (tPrec_tSuccZ_iff (r - s) 0 u u).mp (by simpa [tSuccZ_zero] using hlt)
    exact tPrec_irrefl u hself

theorem bPair_shift_unique_aMap_aMap {w u v : ↥TSet} {r s : ℤ} {n₁ n₂ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (h₁ : (tSuccZ r w).1 = aMap n₁ u.1) (h₂ : (tSuccZ s w).1 = aMap n₂ v.1) :
    r = s ∧ n₁ = n₂ ∧ u = v := by
  have hw₁ : w.1 = bPair (aMap (n₁ - 1) u.1) (tSuccZ (-r) u).1 := by
    have := tSuccZ_aMap_eq (-r) hn₁ u
    have hshift : tSuccZ (-r) ⟨aMap n₁ u.1, aMap_mem_TSet n₁ u.2⟩ = w := by
      have heq : (⟨aMap n₁ u.1, aMap_mem_TSet n₁ u.2⟩ : ↥TSet) = tSuccZ r w := Subtype.ext h₁.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hw₂ : w.1 = bPair (aMap (n₂ - 1) v.1) (tSuccZ (-s) v).1 := by
    have := tSuccZ_aMap_eq (-s) hn₂ v
    have hshift : tSuccZ (-s) ⟨aMap n₂ v.1, aMap_mem_TSet n₂ v.2⟩ = w := by
      have heq : (⟨aMap n₂ v.1, aMap_mem_TSet n₂ v.2⟩ : ↥TSet) = tSuccZ s w := Subtype.ext h₂.symm
      rw [heq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero]
    rwa [hshift] at this
  have hpair := hw₁.symm.trans hw₂
  rw [bPair_inj] at hpair
  have hcontra_two_ge3 : ∀ {a b : ↥TSet} {p q : ℤ} {n : ℕ}, 3 ≤ n →
      a.1 = aMap (n - 1) b.1 → (tSuccZ p a).1 = (tSuccZ q b).1 → False := by
    intro a b p q n hn3 hab hpq
    have ha_eq : a = ⟨aMap (n - 1) b.1, aMap_mem_TSet (n - 1) b.2⟩ := Subtype.ext hab
    have hprec : tPrec b a := by rw [ha_eq]; exact tPrec_of_aMap (by omega) b
    have hshift : a = tSuccZ (q - p) b := by
      have h1 : tSuccZ (-p) (tSuccZ p a) = tSuccZ (-p) (tSuccZ q b) :=
        congrArg (tSuccZ (-p)) (Subtype.ext hpq)
      rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, ← tSuccZ_add] at h1
      simpa [sub_eq_add_neg, add_comm] using h1
    rw [hshift] at hprec
    exact not_tPrec_tSuccZ b (q - p) hprec
  rcases Nat.lt_or_eq_of_le hn₁ with hn₁3 | rfl <;>
  rcases Nat.lt_or_eq_of_le hn₂ with hn₂3 | rfl
  · by_cases hneq : n₁ - 1 = n₂ - 1
    · have hn_eq : n₁ = n₂ := by omega
      subst hn_eq
      rw [aMap_inj (by omega)] at hpair
      have huv : u = v := Subtype.ext hpair.1
      subst huv
      have hrs : -r = -s := tSuccZ_injective_exponent u (Subtype.ext hpair.2)
      exact ⟨by omega, rfl, rfl⟩
    · exact absurd hpair.1 (aMap_ne_aMap (by omega) (by omega) hneq u.1 v.1)
  · rw [show (2 : ℕ) - 1 = 1 from rfl, aMap_one] at hpair
    exact absurd (hcontra_two_ge3 hn₁3 hpair.1.symm hpair.2.symm) id
  · rw [show (2 : ℕ) - 1 = 1 from rfl, aMap_one] at hpair
    exact absurd (hcontra_two_ge3 hn₂3 hpair.1 hpair.2) id
  · rw [show (2 : ℕ) - 1 = 1 from rfl, aMap_one, aMap_one] at hpair
    have huv : u = v := Subtype.ext hpair.1
    subst huv
    have hrs : -r = -s := tSuccZ_injective_exponent u (Subtype.ext hpair.2)
    exact ⟨by omega, rfl, rfl⟩

/-- Orbit Uniqueness Claim (`cantor_robinson.tex`, lines 2682–2757): in any $\mathbb{Z}$-orbit
under $\mathrm{S}^{\mathcal{M}}$, at most one element lies in the union of the images of
$\mathcal{R}_m$ ($m \in \mathbb{Z}$) and $\mathcal{A}_n$ ($n \ge 2$). -/
theorem orbit_unique_rMap_aMap {w : ↥TSet} {r s : ℤ}
    (hr : (∃ (m : ℤ) (u : ↥TSet), (tSuccZ r w).1 = rMap m u.1) ∨
      (∃ (n : ℕ) (u : ↥TSet), 2 ≤ n ∧ (tSuccZ r w).1 = aMap n u.1))
    (hs : (∃ (m : ℤ) (v : ↥TSet), (tSuccZ s w).1 = rMap m v.1) ∨
      (∃ (n : ℕ) (v : ↥TSet), 2 ≤ n ∧ (tSuccZ s w).1 = aMap n v.1)) :
    r = s := by
  rcases hr with ⟨m₁, u, h₁⟩ | ⟨n₁, u, hn₁, h₁⟩ <;>
  rcases hs with ⟨m₂, v, h₂⟩ | ⟨n₂, v, hn₂, h₂⟩
  · exact (bPair_shift_unique_rMap_rMap h₁ h₂).1
  · exact absurd (bPair_shift_unique_rMap_aMap hn₂ h₁ h₂) False.elim
  · exact absurd (bPair_shift_unique_rMap_aMap hn₁ h₂ h₁) False.elim
  · exact (bPair_shift_unique_aMap_aMap hn₁ hn₂ h₁ h₂).1

/-! ### Step-by-step extension invariants and stable base depth -/

/-- Single-step downward closure inside `W`: if `w ∈ D` is built in one `bPair`, `rMap`, or `aMap`
($n \ge 2$) step from elements of `W`, those elements already lie in `D`. -/
def IsStepDownwardClosed (W D : Set ↥TSet) : Prop :=
  (∀ u v w : ↥TSet, u ∈ W → v ∈ W → w ∈ D → w.1 = bPair u.1 v.1 → u ∈ D ∧ v ∈ D) ∧
  (∀ (m : ℤ) (u w : ↥TSet), u ∈ W → w ∈ D → w.1 = rMap m u.1 → u ∈ D) ∧
  (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ W → w ∈ D → w.1 = aMap n u.1 → u ∈ D)

theorem isStepDownwardClosed_def (W D : Set ↥TSet) :
    IsStepDownwardClosed W D ↔
      (∀ u v w : ↥TSet, u ∈ W → v ∈ W → w ∈ D → w.1 = bPair u.1 v.1 → u ∈ D ∧ v ∈ D) ∧
      (∀ (m : ℤ) (u w : ↥TSet), u ∈ W → w ∈ D → w.1 = rMap m u.1 → u ∈ D) ∧
      (∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet, u ∈ W → w ∈ D → w.1 = aMap n u.1 → u ∈ D) :=
  Iff.rfl

/-- Invariants maintained at stage `q` of the step-by-step recursion (`cantor_robinson.tex`,
lines 2568–2618, 3043–3582) for constructing $H_q : D_q \to \mathbb{T}$ extending $F$ on the
stabilized base $D_0 := \mathcal{W}_k(X \cup \{a\}) \cap \mathcal{W}_{k+d}(X)$ inside
$W := \mathcal{W}_k(X \cup \{a\})$. -/
structure ExtStage (k d N : ℕ) (X : Set ↥TSet) (a : ↥TSet) (F : ↥TSet → ↥TSet) where
  /-- Number of $\mathbb{Z}$-orbits adjoined beyond the stabilized base stage $D_0$. -/
  q : ℕ
  /-- Current domain $D_q \subseteq \mathcal{W}_k(X \cup \{a\})$. -/
  dom : Set ↥TSet
  /-- Current partial $L_{\mathbb{T}}$-embedding $H_q : D_q \to \mathbb{T}$. -/
  map : ↥TSet → ↥TSet
  /-- Stage rank recording at which step $0 \le \mathrm{rk}(w) \le q$ each element entered `dom`. -/
  rk : ↥TSet → ℕ
  base_sub : wSet k (insert a X) ∩ wSet (k + d) X ⊆ dom
  dom_sub : dom ⊆ wSet k (insert a X)
  dom_closed_succ : ∀ w ∈ dom, tSucc w ∈ dom
  dom_closed_pred : ∀ w ∈ dom, tPred w ∈ dom
  dom_step_down : IsStepDownwardClosed (wSet k (insert a X)) dom
  agree_base : ∀ w ∈ wSet k (insert a X) ∩ wSet (k + d) X, map w = F w
  good : IsGoodOn dom map
  emb : IsLTEmbeddingOn dom map
  rk_le : ∀ w ∈ dom, rk w ≤ q
  rk_zero_iff : ∀ w ∈ dom, rk w = 0 ↔ w ∈ wSet k (insert a X) ∩ wSet (k + d) X
  rk_tSuccZ : ∀ w ∈ dom, ∀ r : ℤ, rk (tSuccZ r w) = rk w
  /-- Every element of `dom \ D₀` is either in `dZeroSet`, generated from strictly smaller rank
  in `dom`, or mapped into a fresh row `{d^m_n | n > 0}` outside `vUnion (F '' wSet (k + d) X)`. -/
  fresh_or_built : ∀ w ∈ dom, rk w > 0 →
    IsDZero w ∨
    (∃ u ∈ dom, ∃ v ∈ dom, rk u < rk w ∧ rk v < rk w ∧ w.1 = bPair u.1 v.1) ∨
    (∃ (r m : ℤ) (v : ↥TSet), v ∈ dom ∧ rk v < rk w ∧
      w.1 = (tSuccZ r ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1) ∨
    (∃ (r : ℤ) (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ dom ∧ rk v < rk w ∧
      w.1 = (tSuccZ r ⟨aMap n v.1, aMap_mem_TSet n v.2⟩).1) ∨
    (∃ (n : ℕ) (m : ℤ), 0 < n ∧ (map w).1 = dConst n m ∧
      ∀ (s : ℤ), ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet (k + d) X))
  /-- Distinct orbit representatives consumed by the `q` added orbits, all in
  `dom \ wSet (k + d) X`. -/
  orbit_count : ∀ {S : Finset ↥TSet},
    (∀ w ∈ wSet k (insert a X), ∃ v ∈ S, w ∈ tOrbit v) →
    ∃ T ⊆ S, T.card = q ∧ ∀ v ∈ T, v ∈ dom ∧ v ∉ wSet (k + d) X

/-- Stabilization depth `d` of the ascending chain `W ∩ wSet (k + d) X`: there exists `d` such
that `W ∩ wSet (k + d + 1) X = W ∩ wSet (k + d) X` and at least `d` distinct elements of any
orbit-covering Finset `S` of `W` already lie in `wSet (k + d) X`. -/
theorem exists_stable_base_depth {k : ℕ} {X : Set ↥TSet} (a : ↥TSet)
    {S : Finset ↥TSet} (hS_cov : ∀ w ∈ wSet k (insert a X), ∃ v ∈ S, w ∈ tOrbit v) :
    ∃ d : ℕ,
      (wSet k (insert a X) ∩ wSet (k + d + 1) X = wSet k (insert a X) ∩ wSet (k + d) X) ∧
      ∃ T₀ ⊆ S, T₀.card = d ∧ ∀ v ∈ T₀, v ∈ wSet (k + d) X := by
  classical
  let W := wSet k (insert a X)
  let c : ℕ → ℕ := fun d ↦ (S.filter (fun v ↦ v ∈ wSet (k + d) X)).card
  have hc_le : ∀ d, c d ≤ S.card := fun d ↦ Finset.card_filter_le S _
  have hc_step : ∀ d, W ∩ wSet (k + d + 1) X ≠ W ∩ wSet (k + d) X → c d < c (d + 1) := by
    intro d hne
    have hsub : S.filter (fun v ↦ v ∈ wSet (k + d) X) ⊆
        S.filter (fun v ↦ v ∈ wSet (k + (d + 1)) X) := by
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, wSet_mono_left (by omega) X hv.2⟩
    have hssub : S.filter (fun v ↦ v ∈ wSet (k + d) X) ⊂
        S.filter (fun v ↦ v ∈ wSet (k + (d + 1)) X) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      have hnot_sub : ¬ (W ∩ wSet (k + d + 1) X ⊆ W ∩ wSet (k + d) X) := by
        intro h
        exact hne (Set.Subset.antisymm h
          (Set.inter_subset_inter_right W (wSet_mono_left (by omega) X)))
      rcases Set.not_subset.mp hnot_sub with ⟨w, ⟨hwW, hw1⟩, hwn⟩
      have hwn0 : w ∉ wSet (k + d) X := fun hw0 ↦ hwn ⟨hwW, hw0⟩
      rcases hS_cov w hwW with ⟨v, hvS, r, rfl⟩
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hvS, ?_⟩
        have := tSuccZ_mem_wSet (-r) hw1
        rwa [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
      · simp only [Finset.mem_filter, not_and]
        intro _ hv0
        exact hwn0 (tSuccZ_mem_wSet r hv0)
    exact Finset.card_lt_card hssub
  have haux : ∀ m : ℕ, (∀ i < m, W ∩ wSet (k + i + 1) X ≠ W ∩ wSet (k + i) X) → m ≤ c m := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hne
      have hm := ih (fun i hi ↦ hne i (Nat.lt_succ_of_lt hi))
      have hlt := hc_step m (hne m (Nat.lt_succ_self m))
      omega
  have hex : ∃ d ≤ S.card, W ∩ wSet (k + d + 1) X = W ∩ wSet (k + d) X := by
    by_contra hall
    push Not at hall
    have hgt := haux (S.card + 1) (fun i hi ↦ hall i (Nat.lt_succ_iff.mp hi))
    have hle := hc_le (S.card + 1)
    omega
  let d := Nat.find hex
  have hd_spec : d ≤ S.card ∧ W ∩ wSet (k + d + 1) X = W ∩ wSet (k + d) X := Nat.find_spec hex
  have hd_lt : ∀ i < d, W ∩ wSet (k + i + 1) X ≠ W ∩ wSet (k + i) X := by
    intro i hi heq
    exact Nat.find_min hex hi ⟨le_trans (le_of_lt hi) hd_spec.1, heq⟩
  have hd_le_cd : d ≤ c d := haux d hd_lt
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hd_le_cd
  refine ⟨d, hd_spec.2, T₀, hT₀sub.trans (Finset.filter_subset _ S), hT₀card, fun v hv ↦ ?_⟩
  exact (Finset.mem_filter.mp (hT₀sub hv)).2

theorem stable_base_step_down {k d : ℕ} {X : Set ↥TSet} {a : ↥TSet}
    (hstab : wSet k (insert a X) ∩ wSet (k + d + 1) X = wSet k (insert a X) ∩ wSet (k + d) X) :
    IsStepDownwardClosed (wSet k (insert a X)) (wSet k (insert a X) ∩ wSet (k + d) X) := by
  rw [isStepDownwardClosed_def]
  refine ⟨?_, ?_, ?_⟩
  · intro u v w huW hvW hwD hbp
    have hch := bPair_mem_wSet_elim hwD.2 hbp
    exact ⟨hstab ▸ ⟨huW, hch.1⟩, hstab ▸ ⟨hvW, hch.2⟩⟩
  · intro m u w huW hwD hrm
    exact hstab ▸ ⟨huW, rMap_mem_wSet_elim hwD.2 m hrm⟩
  · intro n hn u w huW hwD ham
    exact hstab ▸ ⟨huW, aMap_mem_wSet_elim hwD.2 hn ham⟩

/-! ### Closure-agreement claim and avoiding fresh rows -/

private theorem no_fresh_tSuccZ_of_tPrec {k d : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    {r : ℤ} {u z : ↥TSet}
    (hno : ∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ z)
    (hlt : tPrec u z) :
    (∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ u) ∧
    (∀ (n' : ℕ) (m' : ℤ), 0 < n' →
      (∀ s : ℤ, ⟨dConst n' s, dConst_mem_TSet n' s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
      ¬ tPrecEq ⟨dConst n' m', dConst_mem_TSet n' m'⟩ (tSuccZ r u)) := by
  refine ⟨fun n' m' hn0 hfr hle ↦ hno n' m' hn0 hfr (hle.trans hlt.tPrecEq),
    fun n' m' hn0 hfr hle ↦ ?_⟩
  rw [tPrecEq_def] at hle
  rcases hle with heq_d | hlt_d
  · exact hno n' m' hn0 hfr (heq_d ▸ (tPrec_tSuccZ_left r hlt).tPrecEq)
  · have hlt' : tPrec ⟨dConst n' m', dConst_mem_TSet n' m'⟩ u :=
      (tPrec_tSuccZ_iff 0 r _ _).mp (by simpa [tSuccZ_zero] using hlt_d)
    exact hno n' m' hn0 hfr (tPrec_trans hlt' hlt).tPrecEq

/-- Closure-agreement claim (`cantor_robinson.tex`, lines 3050–3164) relative to base depth `k + d`:
if `L` preserves single closure steps into $\mathsf{Cl}_{M}(\mathcal{W}_{k+d}(X, \mathsf{d}^0_0))$,
agrees with `F` on `wSet (k + d) X`, and fixes `dZeroSet`, and if `H_q(w)` contains no fresh
constant outside `dZeroSet ∪ vUnion (F '' wSet (k + d) X)`, then
`w ∈ clSet (2 * rk w) (wSet (k + d) X ∪ dZeroSet)` and `H_q(w) = L(w)`. -/
theorem stage_eq_clLift_of_no_fresh {k d N M : ℕ} {X : Set ↥TSet} {a : ↥TSet}
    {F L : ↥TSet → ↥TSet} (st : ExtStage k d N X a F) (hq : 2 * st.q < M)
    (hL_step_bPair : ∀ u v w : ↥TSet,
      u ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) →
      v ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet M (wSet (k + d) X ∪ dZeroSet) → w.1 = bPair u.1 v.1 →
      (L w).1 = bPair (L u).1 (L v).1)
    (hL_step_aMap : ∀ (n : ℕ), 2 ≤ n → ∀ u w : ↥TSet,
      u ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet M (wSet (k + d) X ∪ dZeroSet) →
      w.1 = aMap n u.1 → (L w).1 = aMap n (L u).1)
    (hL_step_rMap : ∀ (m : ℤ) (u w : ↥TSet),
      u ∈ clSet (M - 1) (wSet (k + d) X ∪ dZeroSet) →
      w ∈ clSet M (wSet (k + d) X ∪ dZeroSet) →
      w.1 = rMap m u.1 → (L w).1 = rMap m (L u).1)
    (hL_agree : ∀ w ∈ wSet (k + d) X, L w = F w)
    (hL_dZero : ∀ w : ↥TSet, IsDZero w → L w = w) :
    ∀ w ∈ st.dom,
      (∀ (n : ℕ) (m : ℤ), 0 < n →
        (∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
        ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (st.map w)) →
      w ∈ clSet (2 * st.rk w) (wSet (k + d) X ∪ dZeroSet) ∧ st.map w = L w := by
  let Y := wSet (k + d) X ∪ dZeroSet
  have hstrong : ∀ R : ℕ, ∀ w ∈ st.dom, st.rk w ≤ R →
      (∀ (n : ℕ) (m : ℤ), 0 < n →
        (∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet (k + d) X)) →
        ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (st.map w)) →
      w ∈ clSet (2 * st.rk w) Y ∧ st.map w = L w := by
    intro R
    induction R with
    | zero =>
      intro w hw hrk _
      have hrk0 : st.rk w = 0 := Nat.eq_zero_of_le_zero hrk
      have hw0 : w ∈ wSet k (insert a X) ∩ wSet (k + d) X := (st.rk_zero_iff w hw).mp hrk0
      rw [hrk0, Nat.mul_zero, clSet_zero]
      exact ⟨Or.inl hw0.2, (st.agree_base w hw0).trans (hL_agree w hw0.2).symm⟩
    | succ R ih =>
      intro w hw hrk hno
      by_cases hrk0 : st.rk w = 0
      · exact ih w hw (by omega) hno
      have hpos : 0 < st.rk w := Nat.pos_of_ne_zero hrk0
      have hrk_w_le : st.rk w ≤ st.q := st.rk_le w hw
      have h2rk_lt : 2 * st.rk w < M := by omega
      have hmap_succZ : ∀ (r : ℤ) {z : ↥TSet}, z ∈ st.dom →
          st.map (tSuccZ r z) = tSuccZ r (st.map z) := fun r {_} hz ↦
        (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
          (fun x hx ↦ st.emb.tSucc_eq hx) r hz).2
      have hdom_succZ : ∀ (r : ℤ) {z : ↥TSet}, z ∈ st.dom → tSuccZ r z ∈ st.dom := fun r {_} hz ↦
        (IsLTHomOn.tSuccZ_of_closed st.dom_closed_succ st.dom_closed_pred
          (fun x hx ↦ st.emb.tSucc_eq hx) r hz).1
      rcases st.fresh_or_built w hw hpos with
        hd | ⟨u, hu, v, hv, hrku, hrkv, heq⟩ | ⟨r, m, v, hv, hrkv, heq⟩ |
        ⟨r, n, v, hn3, hv, hrkv, heq⟩ | ⟨n, m, hn0, hdw, hfresh⟩
      · refine ⟨subset_clSet _ Y (Or.inr (mem_dZeroSet_iff.mpr hd)), ?_⟩
        rw [st.good.fixes_dZero hw hd, hL_dZero w hd]
      · have hmap_eq : (st.map w).1 = bPair (st.map u).1 (st.map v).1 :=
          (st.emb.isLTMinusEmbeddingOn.bPair_iff hu hv hw).mp heq
        have hlt_u : tPrec (st.map u) (st.map w) := by
          have := tPrec_left_of_bPair (st.map u) (st.map v)
          rwa [show (⟨bPair (st.map u).1 (st.map v).1, _⟩ : ↥TSet) = st.map w from
            Subtype.ext hmap_eq.symm] at this
        have hlt_v : tPrec (st.map v) (st.map w) := by
          have := tPrec_right_of_bPair (st.map u) (st.map v)
          rwa [show (⟨bPair (st.map u).1 (st.map v).1, _⟩ : ↥TSet) = st.map w from
            Subtype.ext hmap_eq.symm] at this
        obtain ⟨hu_cl, huL⟩ := ih u hu (by omega) (no_fresh_tSuccZ_of_tPrec (r := 0) hno hlt_u).1
        obtain ⟨hv_cl, hvL⟩ := ih v hv (by omega) (no_fresh_tSuccZ_of_tPrec (r := 0) hno hlt_v).1
        let p := max (2 * st.rk u) (2 * st.rk v)
        have hp_le : p + 1 ≤ 2 * st.rk w := by omega
        have hw_cl : w ∈ clSet (2 * st.rk w) Y := by
          have := bPair_mem_clSet (clSet_mono_left (le_max_left _ _) Y hu_cl)
            (clSet_mono_left (le_max_right _ _) Y hv_cl)
          rw [show (⟨bPair u.1 v.1, bPair_mem_TSet u.2 v.2⟩ : ↥TSet) = w from Subtype.ext heq.symm]
            at this
          exact clSet_mono_left hp_le Y this
        refine ⟨hw_cl, Subtype.ext ?_⟩
        rw [hmap_eq, huL, hvL, (hL_step_bPair u v w (clSet_mono_left (by omega) Y hu_cl)
          (clSet_mono_left (by omega) Y hv_cl) (clSet_mono_left (by omega) Y hw_cl) heq).symm]
      · have hw_eq : w = tSuccZ r ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ := Subtype.ext heq
        have hrm_dom : (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet) ∈ st.dom := by
          have := hdom_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmap_rm : (st.map ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (st.map v).1 :=
          (st.emb.isLTMinusEmbeddingOn.rMap_iff m hv hrm_dom).mp rfl
        have hmap_w : st.map w =
            tSuccZ r ⟨rMap m (st.map v).1, rMap_mem_TSet m (st.map v).2⟩ := by
          rw [hw_eq, hmap_succZ r hrm_dom]
          exact congrArg (tSuccZ r) (Subtype.ext hmap_rm)
        have hlt_v : tPrec (st.map v) (st.map w) := by
          rw [hmap_w]; exact tPrec_tSuccZ_right r (tPrec_of_rMap m (st.map v))
        have hno_pair := no_fresh_tSuccZ_of_tPrec (r := r) hno hlt_v
        obtain ⟨hv_cl, hvL⟩ := ih v hv (by omega) hno_pair.1
        have hrv_dom : tSuccZ r v ∈ st.dom := hdom_succZ r hv
        have hrv_rk : st.rk (tSuccZ r v) = st.rk v := st.rk_tSuccZ v hv r
        obtain ⟨hrv_cl, hrvL⟩ := ih (tSuccZ r v) hrv_dom (by omega)
          (by rw [hmap_succZ r hv]; exact hno_pair.2)
        rw [hrv_rk] at hrv_cl
        let g' : ↥TSet := ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩
        have hg'_cl : g' ∈ clSet (2 * st.rk v + 1) Y := rMap_mem_clSet (m - 1) hv_cl
        have hw_pair : w.1 = bPair g'.1 (tSuccZ r v).1 := heq.trans (tSuccZ_rMap_eq r m v)
        have hw_cl2 : w ∈ clSet (2 * st.rk v + 2) Y := by
          have := bPair_mem_clSet hg'_cl (clSet_mono_left (Nat.le_succ _) Y hrv_cl)
          rwa [show (⟨bPair g'.1 (tSuccZ r v).1, bPair_mem_TSet g'.2 (tSuccZ r v).2⟩ : ↥TSet) = w
            from Subtype.ext hw_pair.symm] at this
        have hw_cl : w ∈ clSet (2 * st.rk w) Y := clSet_mono_left (by omega) Y hw_cl2
        refine ⟨hw_cl, Subtype.ext ?_⟩
        have hLg' : (L g').1 = rMap (m - 1) (L v).1 :=
          hL_step_rMap (m - 1) v g' (clSet_mono_left (by omega) Y hv_cl)
            (clSet_mono_left (by omega) Y hg'_cl) rfl
        have hLw : (L w).1 = bPair (L g').1 (L (tSuccZ r v)).1 :=
          hL_step_bPair g' (tSuccZ r v) w (clSet_mono_left (by omega) Y hg'_cl)
            (clSet_mono_left (by omega) Y hrv_cl) (clSet_mono_left (by omega) Y hw_cl) hw_pair
        have hmw_val :
            (st.map w).1 = bPair (rMap (m - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
          rw [hmap_w, tSuccZ_rMap_eq r m (st.map v), hmap_succZ r hv]
        rw [hmw_val, hLw, hLg', hvL, hrvL]
      · have hw_eq : w = tSuccZ r ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ := Subtype.ext heq
        have ham_dom : (⟨aMap n v.1, aMap_mem_TSet n v.2⟩ : ↥TSet) ∈ st.dom := by
          have := hdom_succZ (-r) hw
          rwa [hw_eq, ← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
        have hmap_am : (st.map ⟨aMap n v.1, aMap_mem_TSet n v.2⟩).1 = aMap n (st.map v).1 :=
          (st.emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hv ham_dom).mp rfl
        have hmap_w : st.map w =
            tSuccZ r ⟨aMap n (st.map v).1, aMap_mem_TSet n (st.map v).2⟩ := by
          rw [hw_eq, hmap_succZ r ham_dom]
          exact congrArg (tSuccZ r) (Subtype.ext hmap_am)
        have hlt_v : tPrec (st.map v) (st.map w) := by
          rw [hmap_w]; exact tPrec_tSuccZ_right r (tPrec_of_aMap (by omega) (st.map v))
        have hno_pair := no_fresh_tSuccZ_of_tPrec (r := r) hno hlt_v
        obtain ⟨hv_cl, hvL⟩ := ih v hv (by omega) hno_pair.1
        have hrv_dom : tSuccZ r v ∈ st.dom := hdom_succZ r hv
        have hrv_rk : st.rk (tSuccZ r v) = st.rk v := st.rk_tSuccZ v hv r
        obtain ⟨hrv_cl, hrvL⟩ := ih (tSuccZ r v) hrv_dom (by omega)
          (by rw [hmap_succZ r hv]; exact hno_pair.2)
        rw [hrv_rk] at hrv_cl
        let g' : ↥TSet := ⟨aMap (n - 1) v.1, aMap_mem_TSet (n - 1) v.2⟩
        have hg'_cl : g' ∈ clSet (2 * st.rk v + 1) Y := aMap_mem_clSet (by omega) hv_cl
        have hw_pair : w.1 = bPair g'.1 (tSuccZ r v).1 := heq.trans (tSuccZ_aMap_eq r (by omega) v)
        have hw_cl2 : w ∈ clSet (2 * st.rk v + 2) Y := by
          have := bPair_mem_clSet hg'_cl (clSet_mono_left (Nat.le_succ _) Y hrv_cl)
          rwa [show (⟨bPair g'.1 (tSuccZ r v).1, bPair_mem_TSet g'.2 (tSuccZ r v).2⟩ : ↥TSet) = w
            from Subtype.ext hw_pair.symm] at this
        have hw_cl : w ∈ clSet (2 * st.rk w) Y := clSet_mono_left (by omega) Y hw_cl2
        refine ⟨hw_cl, Subtype.ext ?_⟩
        have hLg' : (L g').1 = aMap (n - 1) (L v).1 :=
          hL_step_aMap (n - 1) (by omega) v g' (clSet_mono_left (by omega) Y hv_cl)
            (clSet_mono_left (by omega) Y hg'_cl) rfl
        have hLw : (L w).1 = bPair (L g').1 (L (tSuccZ r v)).1 :=
          hL_step_bPair g' (tSuccZ r v) w (clSet_mono_left (by omega) Y hg'_cl)
            (clSet_mono_left (by omega) Y hrv_cl) (clSet_mono_left (by omega) Y hw_cl) hw_pair
        have hmw_val :
            (st.map w).1 = bPair (aMap (n - 1) (st.map v).1) (st.map (tSuccZ r v)).1 := by
          rw [hmap_w, tSuccZ_aMap_eq r (by omega) (st.map v), hmap_succZ r hv]
        rw [hmw_val, hLw, hLg', hvL, hrvL]
      · have hle : tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (st.map w) := by
          rw [tPrecEq_def]; exact Or.inl (Subtype.ext hdw.symm)
        exact absurd hle (hno n m hn0 hfresh)
  exact fun w hw hno ↦ hstrong (st.rk w) w hw le_rfl hno

/-! ### Avoiding fresh rows, orbit representative choice, and one-step target -/

theorem notMem_vUnion_image_of_orbit_gens {qStar : ℕ} {D : Set ↥TSet} {H : ↥TSet → ↥TSet}
    {A : Set ↥TSet}
    (hH_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ D → H (tSuccZ r w) = tSuccZ r (H w))
    (hA_gen : ∀ w ∈ D, ∃ v ∈ A, ∃ r : ℤ, w = tSuccZ r v) (hA_sub : A ⊆ D)
    (hA_fresh : ∀ s : ℤ, ⟨dConst qStar s, dConst_mem_TSet qStar s⟩ ∉ vUnion (H '' A)) :
    ∀ s : ℤ, ⟨dConst qStar s, dConst_mem_TSet qStar s⟩ ∉ vUnion (H '' D) := by
  intro s hs
  rcases mem_vUnion_iff.mp hs with ⟨r0, hr0⟩
  have hsingle : ∀ r : ℕ, ∀ (Z : Set ↥TSet) (z : ↥TSet),
      z ∈ vSet r Z → ∃ y ∈ Z, z ∈ vSet r {y} := by
    intro r
    induction r with
    | zero => intro Z z hz; rw [vSet_zero] at hz; exact ⟨z, hz, by rw [vSet_zero]; rfl⟩
    | succ r ih =>
      classical
      intro Z z hz
      rcases mem_vSet_succ_iff.mp hz with hp | ⟨u, hu, hzu⟩
      · obtain ⟨y, hy, hyr⟩ := ih Z z hp
        exact ⟨y, hy, vSet_mono_left (Nat.le_succ r) _ hyr⟩
      · obtain ⟨y, hy, hyr⟩ := ih Z u hu
        exact ⟨y, hy, mem_vSet_succ_iff.mpr (Or.inr ⟨u, hyr, hzu⟩)⟩
  obtain ⟨y, ⟨w, hwD, rfl⟩, hwk⟩ := hsingle r0 (H '' D) _ hr0
  have hdw : ⟨dConst qStar s, dConst_mem_TSet qStar s⟩ ∈ vUnion ({H w} : Set ↥TSet) :=
    mem_vUnion_iff.mpr ⟨r0, hwk⟩
  rcases hA_gen w hwD with ⟨v, hvA, r, rfl⟩
  rw [hH_succZ r (hA_sub hvA)] at hdw
  by_cases heq : (⟨dConst qStar s, dConst_mem_TSet qStar s⟩ : ↥TSet) = tSuccZ r (H v)
  · have hHv : H v = ⟨dConst qStar (s - r), dConst_mem_TSet qStar (s - r)⟩ := by
      have := congrArg (tSuccZ (-r)) heq
      rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_dConst] at this
      simpa [sub_eq_add_neg] using this.symm
    exact hA_fresh (s - r) (subset_vUnion (H '' A) (hHv ▸ ⟨v, hvA, rfl⟩))
  · have hdiff : (⟨dConst qStar s, dConst_mem_TSet qStar s⟩ : ↥TSet) ∈
        vUnion ({tSuccZ r (H v)} : Set ↥TSet) \ {tSuccZ r (H v)} := ⟨hdw, heq⟩
    obtain ⟨t, ht⟩ := vUnion_tSuccZ_exists_shift_inv r hdiff
    rw [tSuccZ_dConst] at ht
    exact hA_fresh (s + t)
      (vUnion_mono (Set.singleton_subset_iff.mpr (⟨v, hvA, rfl⟩ : H v ∈ H '' A)) ht.1)

theorem not_tPrecEq_dConst_of_notMem_vUnion {n : ℕ} {Z : Set ↥TSet}
    (hZ : ∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion Z)
    {y : ↥TSet} (hy : y ∈ Z) (m : ℤ) :
    ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ y := by
  rw [tPrecEq_def]
  rintro (heq | hlt)
  · exact hZ m (subset_vUnion Z (heq ▸ hy))
  · rw [tPrec_def] at hlt
    rcases hlt with ⟨s, hs⟩
    rw [tSuccZ_dConst] at hs
    exact hZ (m + s) (vUnion_mono (Set.singleton_subset_iff.mpr hy) hs.1)

theorem no_fresh_of_mem_wSet {k : ℕ} {X : Set ↥TSet} {F : ↥TSet → ↥TSet}
    {y : ↥TSet} (hy : y ∈ wSet k X) :
    ∀ (n : ℕ) (m : ℤ), 0 < n →
      (∀ s : ℤ, ⟨dConst n s, dConst_mem_TSet n s⟩ ∉ vUnion (F '' wSet k X)) →
      ¬ tPrecEq ⟨dConst n m, dConst_mem_TSet n m⟩ (F y) :=
  fun _ m _ hfr ↦ not_tPrecEq_dConst_of_notMem_vUnion hfr ⟨y, hy, rfl⟩ m

theorem exists_orbit_rep_avoiding_shifted_rMap_aMap {D W : Set ↥TSet}
    (hD_succ : ∀ w ∈ D, tSucc w ∈ D) (hD_pred : ∀ w ∈ D, tPred w ∈ D)
    {g₀ : ↥TSet} (hg₀W : g₀ ∈ W) (hg₀D : g₀ ∉ D)
    (hW_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ W → tSuccZ r w ∈ W)
    (hmin : ∀ u ∈ W \ D, ¬ tPrec u g₀) :
    ∃ g : ↥TSet, g ∈ tOrbit g₀ ∧ g ∈ W ∧ g ∉ D ∧
      (∀ u ∈ W \ D, ¬ tPrec u g) ∧
      (∀ (r : ℤ), r ≠ 0 → ∀ v ∈ D,
        (∀ m : ℤ, (tSuccZ r g).1 ≠ rMap m v.1) ∧
        (∀ n : ℕ, 3 ≤ n → (tSuccZ r g).1 ≠ aMap n v.1)) := by
  have hD_succZ : ∀ (r : ℤ) {w : ↥TSet}, w ∈ D → tSuccZ r w ∈ D := fun r {_} hw ↦
    (IsLTHomOn.tSuccZ_of_closed hD_succ hD_pred (fun _ _ ↦ rfl) r hw).1
  by_cases hhit : ∃ (r : ℤ) (v : ↥TSet), v ∈ D ∧
      ((∃ m : ℤ, (tSuccZ r g₀).1 = rMap m v.1) ∨
        (∃ n : ℕ, 3 ≤ n ∧ (tSuccZ r g₀).1 = aMap n v.1))
  · rcases hhit with ⟨r₀, v₀, hv₀D, hr₀⟩
    refine ⟨tSuccZ r₀ g₀, ⟨r₀, rfl⟩, hW_succZ r₀ hg₀W, ?_, ?_, ?_⟩
    · intro hmem
      have := hD_succZ (-r₀) hmem
      rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero] at this
      exact hg₀D this
    · intro u hu hlt
      exact hmin u hu ((tPrec_tSuccZ_iff 0 r₀ u g₀).mp (by simpa [tSuccZ_zero] using hlt))
    · intro r hr v _
      have hr₀' : (∃ (m : ℤ) (u : ↥TSet), (tSuccZ r₀ g₀).1 = rMap m u.1) ∨
          (∃ (n : ℕ) (u : ↥TSet), 2 ≤ n ∧ (tSuccZ r₀ g₀).1 = aMap n u.1) := by
        rcases hr₀ with ⟨m, hm⟩ | ⟨n, hn3, hn⟩
        · exact Or.inl ⟨m, v₀, hm⟩
        · exact Or.inr ⟨n, v₀, by omega, hn⟩
      refine ⟨fun m heq ↦ hr ?_, fun n hn3 heq ↦ hr ?_⟩
      · rw [← tSuccZ_add] at heq
        have huniq := orbit_unique_rMap_aMap (Or.inl ⟨m, v, heq⟩) hr₀'
        omega
      · rw [← tSuccZ_add] at heq
        have huniq := orbit_unique_rMap_aMap (Or.inr ⟨n, v, by omega, heq⟩) hr₀'
        omega
  · refine ⟨g₀, mem_tOrbit_self g₀, hg₀W, hg₀D, hmin, ?_⟩
    intro r _ v hvD
    refine ⟨fun m heq ↦ hhit ⟨r, v, hvD, Or.inl ⟨m, heq⟩⟩,
      fun n hn3 heq ↦ hhit ⟨r, v, hvD, Or.inr ⟨n, hn3, heq⟩⟩⟩

theorem step_target_well_defined {D : Set ↥TSet} {H : ↥TSet → ↥TSet}
    (hH_emb : IsLTEmbeddingOn D H) (hH_good : IsGoodOn D H) (g : ↥TSet) (qStar : ℕ) :
    ∃ yG : ↥TSet,
      (∀ u v : ↥TSet, u ∈ D → v ∈ D → g.1 = bPair u.1 v.1 →
        yG.1 = bPair (H u).1 (H v).1) ∧
      (∀ (m : ℤ) (v : ↥TSet), v ∈ D → g.1 = rMap m v.1 → yG.1 = rMap m (H v).1) ∧
      (∀ (n : ℕ) (v : ↥TSet), 3 ≤ n → v ∈ D → g.1 = aMap n v.1 → yG.1 = aMap n (H v).1) ∧
      (IsDZero g → yG = g) ∧
      (¬ IsDZero g →
        (¬ ∃ u ∈ D, ∃ v ∈ D, g.1 = bPair u.1 v.1) →
        (¬ ∃ (m : ℤ) (v : ↥TSet), v ∈ D ∧ g.1 = rMap m v.1) →
        (¬ ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ D ∧ g.1 = aMap n v.1) →
        yG = ⟨dConst qStar (tChi g), dConst_mem_TSet qStar (tChi g)⟩) ∧
      tChi yG = tChi g := by
  classical
  by_cases hD0 : IsDZero g
  · refine ⟨g, ?_, ?_, ?_, fun _ ↦ rfl, fun hn _ _ _ ↦ absurd hD0 hn, rfl⟩
    · intro u v _ _ hbp
      rw [isDZero_def] at hD0; rcases hD0 with ⟨r, hr⟩
      exact absurd (hr.symm.trans hbp) (dConst_ne_bPair 0 r u.1 v.1)
    · intro m v _ hrm
      rw [isDZero_def] at hD0; rcases hD0 with ⟨r, hr⟩
      exact absurd (hr.symm.trans hrm) (dConst_ne_rMap 0 r m v.1)
    · intro n v hn3 _ ham
      rw [isDZero_def] at hD0; rcases hD0 with ⟨r, hr⟩
      exact absurd (hr.symm.trans ham) (dConst_ne_aMap 0 r (by omega) v.1)
  · by_cases hrm : ∃ (m : ℤ) (v : ↥TSet), v ∈ D ∧ g.1 = rMap m v.1
    · rcases hrm with ⟨m₀, v₀, hv₀D, hg₀⟩
      let yG : ↥TSet := ⟨rMap m₀ (H v₀).1, rMap_mem_TSet m₀ (H v₀).2⟩
      refine ⟨yG, ?_, ?_, ?_, fun hd ↦ absurd hd hD0,
        fun _ _ hnr _ ↦ absurd ⟨m₀, v₀, hv₀D, hg₀⟩ hnr, ?_⟩
      · intro u v huD hvD hbp
        have heq := hg₀.symm.trans hbp
        rw [rMap_eq_bPair, bPair_inj] at heq
        have hv_eq : v = v₀ := Subtype.ext heq.2.symm
        subst hv_eq
        have hHu : (H u).1 = rMap (m₀ - 1) (H v).1 :=
          (hH_emb.isLTMinusEmbeddingOn.rMap_iff (m₀ - 1) hv₀D huD).mp heq.1.symm
        change rMap m₀ (H v).1 = bPair (H u).1 (H v).1
        rw [rMap_eq_bPair, hHu]
      · intro m v hvD hg
        have heq := hg₀.symm.trans hg
        by_cases hm : m₀ = m
        · subst hm
          rw [rMap_inj] at heq
          have hv_eq : v = v₀ := Subtype.ext heq.symm
          subst hv_eq; rfl
        · exact absurd heq (rMap_ne_rMap hm v₀.1 v.1)
      · intro n v hn3 _ hg
        exact absurd (hg₀.symm.trans hg) (rMap_ne_aMap m₀ (by omega) v₀.1 v.1)
      · have hg_eq : g = ⟨rMap m₀ v₀.1, rMap_mem_TSet m₀ v₀.2⟩ := Subtype.ext hg₀
        rw [hg_eq, tChi_rMap, tChi_rMap, hH_good.tChi_eq hv₀D]
    · by_cases ham : ∃ (n : ℕ) (v : ↥TSet), 3 ≤ n ∧ v ∈ D ∧ g.1 = aMap n v.1
      · rcases ham with ⟨n₀, v₀, hn₀3, hv₀D, hg₀⟩
        let yG : ↥TSet := ⟨aMap n₀ (H v₀).1, aMap_mem_TSet n₀ (H v₀).2⟩
        refine ⟨yG, ?_, ?_, ?_, fun hd ↦ absurd hd hD0,
          fun _ _ _ hna ↦ absurd ⟨n₀, v₀, hn₀3, hv₀D, hg₀⟩ hna, ?_⟩
        · intro u v huD hvD hbp
          have heq := hg₀.symm.trans hbp
          rw [aMap_eq_bPair (by omega), bPair_inj] at heq
          have hv_eq : v = v₀ := Subtype.ext heq.2.symm
          subst hv_eq
          have hHu : (H u).1 = aMap (n₀ - 1) (H v).1 :=
            (hH_emb.isLTMinusEmbeddingOn.aMap_iff (by omega) hv₀D huD).mp heq.1.symm
          change aMap n₀ (H v).1 = bPair (H u).1 (H v).1
          rw [aMap_eq_bPair (by omega), hHu]
        · intro m v hvD hg
          exact absurd ⟨m, v, hvD, hg⟩ hrm
        · intro n v hn3 hvD hg
          have heq := hg₀.symm.trans hg
          by_cases hn : n₀ = n
          · subst hn
            rw [aMap_inj (by omega)] at heq
            have hv_eq : v = v₀ := Subtype.ext heq.symm
            subst hv_eq; rfl
          · exact absurd heq (aMap_ne_aMap (by omega) (by omega) hn v₀.1 v.1)
        · have hg_eq : g = ⟨aMap n₀ v₀.1, aMap_mem_TSet n₀ v₀.2⟩ := Subtype.ext hg₀
          rw [hg_eq, tChi_aMap, tChi_aMap, hH_good.tChi_eq hv₀D]
      · by_cases hbp : ∃ u ∈ D, ∃ v ∈ D, g.1 = bPair u.1 v.1
        · rcases hbp with ⟨u₀, hu₀D, v₀, hv₀D, hg₀⟩
          let yG : ↥TSet := ⟨bPair (H u₀).1 (H v₀).1, bPair_mem_TSet (H u₀).2 (H v₀).2⟩
          refine ⟨yG, ?_, ?_, ?_, fun hd ↦ absurd hd hD0,
            fun _ hnb _ _ ↦ absurd ⟨u₀, hu₀D, v₀, hv₀D, hg₀⟩ hnb, ?_⟩
          · intro u v _ _ hg
            have heq := hg₀.symm.trans hg
            rw [bPair_inj] at heq
            have hu_eq : u = u₀ := Subtype.ext heq.1.symm
            have hv_eq : v = v₀ := Subtype.ext heq.2.symm
            subst hu_eq; subst hv_eq; rfl
          · intro m v hvD hg
            exact absurd ⟨m, v, hvD, hg⟩ hrm
          · intro n v hn3 hvD hg
            exact absurd ⟨n, v, hn3, hvD, hg⟩ ham
          · have hg_eq : g = ⟨bPair u₀.1 v₀.1, bPair_mem_TSet u₀.2 v₀.2⟩ := Subtype.ext hg₀
            rw [hg_eq, tChi_bPair, tChi_bPair, hH_good.tChi_eq hv₀D]
        · refine ⟨⟨dConst qStar (tChi g), dConst_mem_TSet qStar (tChi g)⟩,
            fun u v hu hv h ↦ absurd ⟨u, hu, v, hv, h⟩ hbp,
            fun m v hv h ↦ absurd ⟨m, v, hv, h⟩ hrm,
            fun n v hn hv h ↦ absurd ⟨n, v, hn, hv, h⟩ ham,
            fun hd ↦ absurd hd hD0, fun _ _ _ _ ↦ rfl, tChi_dConst qStar (tChi g)⟩

end Papers.arxiv_2509_15191
