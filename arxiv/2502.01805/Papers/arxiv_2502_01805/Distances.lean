module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "Incidence Gain Graphs and
   Generalized Quadrangles", arXiv:2502.01805, https://arxiv.org/abs/2502.01805. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01805.Construction

/-!
# Distances and Chain Uniqueness in `M(Γ, φ)`

Formalizes Lemmas 3 and 4 from Subsection 1.2 of the source paper, governing distances and unique
chains in `M(Γ, φ)` when `(P, L)` is a linear space.

## Main declarations

- `Papers.«arxiv-2502.01805».lemma3_item1`, `Papers.«arxiv-2502.01805».lemma3_item2`,
  `Papers.«arxiv-2502.01805».lemma3_item3`, `Papers.«arxiv-2502.01805».lemma3_item4`:
  odd-distance characterizations and unique chains of length `1` and `3`.
- `Papers.«arxiv-2502.01805».lemma4_literal_counterexample`,
  `Papers.«arxiv-2502.01805».lemma4_literal_counterexample_general`: refutation of the literal
  `d(u, v) ≤ 2` formulation of Lemma 4 when `u = v`.
- `Papers.«arxiv-2502.01805».lemma4_case2`, `Papers.«arxiv-2502.01805».lemma4`,
  `Papers.«arxiv-2502.01805».lemma4_of_ne_of_le`: sharp repair of Lemma 4 for `d(u, v) = 2`
  (equivalently `u ≠ v` and `d(u, v) ≤ 2`).

## Source correspondence

- `main.tex` (`arXiv:2502.01805v1`), Subsection 1.2:
  - Lemma 3 (`main.tex:153-171`): `lemma3_item1`, `lemma3_item2`, `lemma3_item3`, `lemma3_item4`.
  - Lemma 4 (`main.tex:173-189`): `lemma4_literal_counterexample`,
    `lemma4_literal_counterexample_general`, `lemma4_case2`, `lemma4`, `lemma4_of_ne_of_le`.

## Formalization notes

Lemma 4 (`main.tex:173-175`) assumes `d(u, v) ≤ 2` for same-type `u, v` and concludes there is a
unique `2`-chain from `u` to `v`. At `u = v` (`d(u, v) = 0 ≤ 2`), e.g. `u = v = z_{p, λ}`, at
least two distinct `2`-chains exist (`(z_{p, λ}, x_p, z_{p, λ})` and
`(z_{p, λ}, y_{b, φ(bp)⁻¹ • λ}, z_{p, λ})`), and Case 2 (`u = v = x_p`) yields a unique
`0`-chain rather than a `2`-chain; likewise Case 4 (`y_{b, λ}` to `y_{b', μ}`) requires
`u ≠ v` so `b ≠ b'`. Formalized via `lemma4_literal_counterexample` and sharp `edist = 2`
repair `lemma4` (see `Papers/arxiv-2502.01805/README.md`, `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2502_01805

universe u v w z

/-! ### Graph walk extensionality and Levi distance helpers -/

lemma adj_x_mk_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {p q : P} {lam : Λ} :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj (.inl (.x p)) (.inr ⟨q, lam⟩) ↔
      p = q :=
  Iff.rfl

lemma adj_mk_x_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {q p : P} {lam : Λ} :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj (.inr ⟨q, lam⟩) (.inl (.x p)) ↔
      p = q :=
  Iff.rfl

lemma adj_y_mk_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {b : L} {lam : Λ} {p : P} {mu : Λ} :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj (.inl (.y b lam)) (.inr ⟨p, mu⟩) ↔
      ∃ h : p ∈ b, φ (FreeGroup.of ⟨(b, p), h⟩) • lam = mu :=
  Iff.rfl

lemma adj_mk_y_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {p : P} {mu : Λ} {b : L} {lam : Λ} :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj (.inr ⟨p, mu⟩) (.inl (.y b lam)) ↔
      ∃ h : p ∈ b, φ (FreeGroup.of ⟨(b, p), h⟩) • lam = mu :=
  Iff.rfl

lemma existsUnique_walk_length_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : ∃! w : G.Walk u v, w.length = 1 := by
  refine ⟨.cons h .nil, rfl, fun w hw ↦ ?_⟩
  rcases w with _ | ⟨ha, _ | _⟩
  · cases hw
  · rfl
  · simp only [SimpleGraph.Walk.length_cons] at hw; omega

private lemma edist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.edist u v = 1 := by
  refine le_antisymm ((SimpleGraph.Walk.cons h .nil).edist_le.trans (by simp)) ?_
  have hne : u ≠ v := h.ne
  by_contra hlt
  have h0 : G.edist u v = 0 := Order.lt_one_iff.mp (lt_of_not_ge hlt)
  exact hne (SimpleGraph.edist_eq_zero_iff.mp h0)

lemma walk_length_zero_unique {V : Type*} {G : SimpleGraph V} {u v : V}
    (w₁ w₂ : G.Walk u v) (h₁ : w₁.length = 0) (h₂ : w₂.length = 0) : w₁ = w₂ := by
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at h₂
  | cons _ _ => simp at h₁

private lemma walk_length_two_ext {V : Type*} {G : SimpleGraph V} {u v : V} {w₁ w₂ : G.Walk u v}
    (h₁ : w₁.length = 2) (h₂ : w₂.length = 2) (hv : w₁.getVert 1 = w₂.getVert 1) :
    w₁ = w₂ := by
  rcases w₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩
  · cases h₁
  · cases h₁
  · rcases w₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩
    · cases h₂
    · cases h₂
    · have hget : (SimpleGraph.Walk.cons a₁ (.cons b₁ .nil)).getVert 1 =
          (SimpleGraph.Walk.cons a₂ (.cons b₂ .nil)).getVert 1 := hv
      dsimp only [SimpleGraph.Walk.getVert] at hget
      subst hget
      rfl
    · simp only [SimpleGraph.Walk.length_cons] at h₂; omega
  · simp only [SimpleGraph.Walk.length_cons] at h₁; omega

lemma walk_length_three_ext {V : Type*} {G : SimpleGraph V} {u v : V} {w₁ w₂ : G.Walk u v}
    (h₁ : w₁.length = 3) (h₂ : w₂.length = 3)
    (hv₁ : w₁.getVert 1 = w₂.getVert 1) (hv₂ : w₁.getVert 2 = w₂.getVert 2) :
    w₁ = w₂ := by
  rcases w₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩
  · cases h₁
  · cases h₁
  · cases h₁
  · rcases w₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩
    · cases h₂
    · cases h₂
    · cases h₂
    · have hget₁ : (SimpleGraph.Walk.cons a₁ (.cons b₁ (.cons c₁ .nil))).getVert 1 =
          (SimpleGraph.Walk.cons a₂ (.cons b₂ (.cons c₂ .nil))).getVert 1 := hv₁
      have hget₂ : (SimpleGraph.Walk.cons a₁ (.cons b₁ (.cons c₁ .nil))).getVert 2 =
          (SimpleGraph.Walk.cons a₂ (.cons b₂ (.cons c₂ .nil))).getVert 2 := hv₂
      dsimp only [SimpleGraph.Walk.getVert] at hget₁ hget₂
      subst hget₁
      subst hget₂
      rfl
    · simp only [SimpleGraph.Walk.length_cons] at h₂; omega
  · simp only [SimpleGraph.Walk.length_cons] at h₁; omega

private lemma walk_length_two_elim {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hw : w.length = 2) : G.Adj u (w.getVert 1) ∧ G.Adj (w.getVert 1) v := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · cases hw
  · cases hw
  · exact ⟨a, b⟩
  · simp only [SimpleGraph.Walk.length_cons] at hw; omega

lemma walk_length_three_elim {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (hw : w.length = 3) :
    G.Adj u (w.getVert 1) ∧ G.Adj (w.getVert 1) (w.getVert 2) ∧ G.Adj (w.getVert 2) v := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · cases hw
  · cases hw
  · cases hw
  · exact ⟨a, b, c⟩
  · simp only [SimpleGraph.Walk.length_cons] at hw; omega

lemma edist_eq_three_of_walk_of_not_adj {P' L' : Type*} [Membership P' L']
    {p : P'} {l : L'} (hnot : p ∉ l)
    (w : (Configuration.leviGraph P' L').Walk (.inl p) (.inr l)) (hw : w.length = 3) :
    (Configuration.leviGraph P' L').edist (.inl p) (.inr l) = 3 := by
  refine le_antisymm (w.edist_le.trans (by simp [hw])) ?_
  have hreach : (Configuration.leviGraph P' L').Reachable (.inl p) (.inr l) := ⟨w⟩
  obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_edist
  have hodd : Odd w₀.length := Configuration.odd_length_walk_leviGraph_inl_inr w₀
  have hne1 : w₀.length ≠ 1 := fun h1 ↦ hnot (w₀.adj_of_length_eq_one h1)
  have h3 : 3 ≤ w₀.length := by obtain ⟨k, hk⟩ := hodd; omega
  rw [← hw₀]
  exact Nat.cast_le.mpr h3

lemma exists_walk_of_edist_eq {V : Type*} {G : SimpleGraph V} {u v : V} {n : ℕ}
    (h : G.edist u v = n) : ∃ w : G.Walk u v, w.length = n := by
  have hreach : G.Reachable u v :=
    SimpleGraph.reachable_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top n)
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
  exact ⟨w, Nat.cast_injective (hw.trans h)⟩

/-! ### Lemma 3: Odd distances in M(Γ, φ) -/

section Lemma3Base

variable {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
  [Membership P L] [Group G] [MulAction G Λ]
  (φ : FreeGroup (IncidenceEdge P L) →* G)

/-- Lemma 3, Item 1: if `p = q`, then `d(x_p, z_{q, λ}) = 1` and `(x_p, z_{q, λ})` is the
unique `1`-chain from `x_p` to `z_{q, λ}`. -/
theorem lemma3_item1 {p q : P} (hpq : p = q) (lam : Λ) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
        (.inl (.x p)) (.inr ⟨q, lam⟩) = 1 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.x p)) (.inr ⟨q, lam⟩), w.length = 1 := by
  subst hpq
  have hadj : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj
      (.inl (.x p)) (.inr ⟨p, lam⟩) := rfl
  exact ⟨edist_eq_one_of_adj hadj, existsUnique_walk_length_one_of_adj hadj⟩

/-- Lemma 3, Item 3: if `p ∈ b` and `μ = φ(bp) • λ`, then `d(y_{b, λ}, z_{p, μ}) = 1` and
`(y_{b, λ}, z_{p, μ})` is the unique `1`-chain from `y_{b, λ}` to `z_{p, μ}`. -/
theorem lemma3_item3 {b : L} {p : P} (hpb : p ∈ b) {lam mu : Λ}
    (hmu : mu = φ (FreeGroup.of ⟨(b, p), hpb⟩) • lam) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
        (.inl (.y b lam)) (.inr ⟨p, mu⟩) = 1 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.y b lam)) (.inr ⟨p, mu⟩), w.length = 1 := by
  have hadj : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj
      (.inl (.y b lam)) (.inr ⟨p, mu⟩) := ⟨hpb, hmu.symm⟩
  exact ⟨edist_eq_one_of_adj hadj, existsUnique_walk_length_one_of_adj hadj⟩

end Lemma3Base

section Lemma3Linear

variable {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
  [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
  (φ : FreeGroup (IncidenceEdge P L) →* G)

/-- Lemma 3, Item 2: if `p ≠ q`, then `d(x_p, z_{q, λ}) = 3` and there is a unique `3`-chain in
`M(Γ, φ)` from `x_p` to `z_{q, λ}`. -/
theorem lemma3_item2 {p q : P} (hpq : p ≠ q) (lam : Λ) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
        (.inl (.x p)) (.inr ⟨q, lam⟩) = 3 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.x p)) (.inr ⟨q, lam⟩), w.length = 3 := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  let b' : L := IsLinearSpace.lineThrough (P := P) (L := L) hpq
  have hpb' : p ∈ b' := IsLinearSpace.mem_lineThrough_left (L := L) hpq
  have hqb' : q ∈ b' := IsLinearSpace.mem_lineThrough_right (L := L) hpq
  let lam₂ : Λ := (φ (FreeGroup.of ⟨(b', q), hqb'⟩))⁻¹ • lam
  let lam₁ : Λ := φ (FreeGroup.of ⟨(b', p), hpb'⟩) • lam₂
  have h01 : G'.Adj (.inl (.x p)) (.inr ⟨p, lam₁⟩) := rfl
  have h12 : G'.Adj (.inr ⟨p, lam₁⟩) (.inl (.y b' lam₂)) := ⟨hpb', rfl⟩
  have h23 : G'.Adj (.inl (.y b' lam₂)) (.inr ⟨q, lam⟩) :=
    ⟨hqb', by simp [lam₂, smul_inv_smul]⟩
  let w₀ : G'.Walk (.inl (.x p)) (.inr ⟨q, lam⟩) := .cons h01 (.cons h12 (.cons h23 .nil))
  refine ⟨edist_eq_three_of_walk_of_not_adj (fun hmem ↦ hpq hmem) w₀ rfl,
    ⟨w₀, rfl, fun w hw ↦ ?_⟩⟩
  obtain ⟨ha, hb, hc⟩ := walk_length_three_elim w hw
  rcases h1 : w.getVert 1 with u₁ | ⟨p₁, mu₁⟩
  · rw [h1] at ha; exact False.elim ha
  · rw [h1, adj_x_mk_iff] at ha
    obtain rfl : p = p₁ := ha
    rcases h2 : w.getVert 2 with u₂ | l₂
    · rw [h1, h2] at hb
      rw [h2] at hc
      rcases u₂ with r | ⟨b'', nu₂⟩
      · rw [adj_mk_x_iff] at hb
        rw [adj_x_mk_iff] at hc
        exact False.elim (hpq (hb.symm.trans hc))
      · rw [adj_mk_y_iff] at hb
        rw [adj_y_mk_iff] at hc
        obtain ⟨hp'', hmu₁⟩ := hb
        obtain ⟨hq'', hlam⟩ := hc
        have hb_eq : b'' = b' := IsLinearSpace.lineThrough_eq hpq hp'' hq''
        subst hb_eq
        have hnu₂ : nu₂ = lam₂ := by
          simp only [lam₂]
          rw [← hlam, inv_smul_smul]
        subst hnu₂
        have hmu_eq : mu₁ = lam₁ := hmu₁.symm
        subst hmu_eq
        exact walk_length_three_ext hw rfl (by simpa [w₀] using h1) (by simpa [w₀] using h2)
    · rw [h2] at hc; exact False.elim hc

/-- Lemma 3, Item 4: if `p ∈ b` and `μ ≠ φ(bp) • λ`, then `d(y_{b, λ}, z_{p, μ}) = 3` and
there is a unique `3`-chain in `M(Γ, φ)` from `y_{b, λ}` to `z_{p, μ}`. -/
theorem lemma3_item4 {b : L} {p : P} (hpb : p ∈ b) {lam mu : Λ}
    (hmu : mu ≠ φ (FreeGroup.of ⟨(b, p), hpb⟩) • lam) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
        (.inl (.y b lam)) (.inr ⟨p, mu⟩) = 3 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.y b lam)) (.inr ⟨p, mu⟩), w.length = 3 := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  let lam₁ : Λ := φ (FreeGroup.of ⟨(b, p), hpb⟩) • lam
  have h01 : G'.Adj (.inl (.y b lam)) (.inr ⟨p, lam₁⟩) := ⟨hpb, rfl⟩
  have h12 : G'.Adj (.inr ⟨p, lam₁⟩) (.inl (.x p)) := rfl
  have h23 : G'.Adj (.inl (.x p)) (.inr ⟨p, mu⟩) := rfl
  let w₀ : G'.Walk (.inl (.y b lam)) (.inr ⟨p, mu⟩) := .cons h01 (.cons h12 (.cons h23 .nil))
  have hnot : MPoint.y b lam ∉ (⟨p, mu⟩ : MLine φ Λ) := fun ⟨_, heq⟩ ↦ hmu heq.symm
  refine ⟨edist_eq_three_of_walk_of_not_adj hnot w₀ rfl, ⟨w₀, rfl, fun w hw ↦ ?_⟩⟩
  obtain ⟨ha, hb, hc⟩ := walk_length_three_elim w hw
  rcases h1 : w.getVert 1 with u₁ | ⟨p', mu₁⟩
  · rw [h1] at ha; exact False.elim ha
  · rw [h1, adj_y_mk_iff] at ha
    obtain ⟨hp'b, hmu₁⟩ := ha
    rcases h2 : w.getVert 2 with u₂ | l₂
    · rw [h1, h2] at hb
      rw [h2] at hc
      rcases u₂ with r | ⟨b', lam₂⟩
      · rw [adj_mk_x_iff] at hb
        rw [adj_x_mk_iff] at hc
        have hpp' : p = p' := hc.symm.trans hb
        subst hpp'
        have hmu_eq : mu₁ = lam₁ := hmu₁.symm
        subst hmu_eq
        rw [hc] at h2
        exact walk_length_three_ext hw rfl (by simpa [w₀] using h1) (by simpa [w₀] using h2)
      · rw [adj_mk_y_iff] at hb
        rw [adj_y_mk_iff] at hc
        obtain ⟨hp'b', hlam₁'⟩ := hb
        obtain ⟨hpb', hmu'⟩ := hc
        by_cases hpp' : p' = p
        · subst hpp'
          have h1' : φ (FreeGroup.of ⟨(b', p'), hp'b'⟩) • lam₂ =
              φ (FreeGroup.of ⟨(b', p'), hpb'⟩) • lam₂ := rfl
          exact False.elim (hmu (hmu'.symm.trans (h1' ▸ hlam₁'.trans hmu₁.symm)))
        · have hb' : b' = b :=
            Configuration.PartialLinear.eq_of_ne_point hpp' hp'b' hpb' hp'b hpb
          subst hb'
          have hlam₂_eq : lam₂ = lam := by
            have hinv := congrArg ((φ (FreeGroup.of ⟨(b', p'), hp'b'⟩))⁻¹ • ·)
              (hlam₁'.trans hmu₁.symm)
            simpa [inv_smul_smul] using hinv
          subst hlam₂_eq
          exact False.elim (hmu hmu'.symm)
    · rw [h2] at hc; exact False.elim hc

end Lemma3Linear

/-! ### Lemma 4: Counterexample for literal `edist ≤ 2` and sharp `edist = 2` repair -/

section Lemma4

/-- Counterexample showing the literal `d(u, v) ≤ 2` statement of Lemma 4 (`main.tex:173-175`)
fails at `u = v` for every linear space `(P, L)`, group `G`, nonempty `Λ`, and gain `φ`. -/
theorem lemma4_literal_counterexample_general
    {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [hLS : IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    ∃ u v : MPoint P L Λ ⊕ MLine φ Λ,
      ((∃ a b, u = .inl a ∧ v = .inl b) ∨ (∃ a b, u = .inr a ∧ v = .inr b)) ∧
      (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist u v ≤ 2 ∧
      ¬ ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk u v,
        w.length = 2 := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  obtain ⟨p, b, hpb⟩ := hLS.instIsIncidenceStructure.exists_mem
  obtain ⟨lam⟩ := ‹Nonempty Λ›
  let z₀ : MLine φ Λ := ⟨p, lam⟩
  let mu : Λ := (φ (FreeGroup.of ⟨(b, p), hpb⟩))⁻¹ • lam
  have h1 : G'.Adj (.inr z₀) (.inl (.x p)) := (adj_mk_x_iff φ).mpr rfl
  have h2 : G'.Adj (.inl (.x p)) (.inr z₀) := (adj_x_mk_iff φ).mpr rfl
  have h3 : G'.Adj (.inr z₀) (.inl (.y b mu)) :=
    (adj_mk_y_iff φ).mpr ⟨hpb, by simp [mu, smul_inv_smul]⟩
  have h4 : G'.Adj (.inl (.y b mu)) (.inr z₀) :=
    (adj_y_mk_iff φ).mpr ⟨hpb, by simp [mu, smul_inv_smul]⟩
  let w₁ : G'.Walk (.inr z₀) (.inr z₀) := .cons h1 (.cons h2 .nil)
  let w₂ : G'.Walk (.inr z₀) (.inr z₀) := .cons h3 (.cons h4 .nil)
  refine ⟨.inr z₀, .inr z₀, Or.inr ⟨z₀, z₀, rfl, rfl⟩, by simp, fun ⟨w, _, huniq⟩ ↦ ?_⟩
  have heq : w₁ = w₂ := (huniq w₁ rfl).trans (huniq w₂ rfl).symm
  have hv := congrArg (fun p : G'.Walk (.inr z₀) (.inr z₀) ↦ p.getVert 1) heq
  simp [w₁, w₂] at hv

/-- Standard-Lean-axioms closed witness refuting the literal `d(u, v) ≤ 2` statement of Lemma 4
on the `3`-point linear space (`Fin 3`, complete lines of size `2`) with trivial gain. -/
theorem lemma4_literal_counterexample :
    ∃ (P L : Type) (_ : Membership P L) (G Λ : Type) (_ : Group G) (_ : MulAction G Λ)
      (_ : IsLinearSpace P L) (_ : Nonempty Λ) (φ : FreeGroup (IncidenceEdge P L) →* G)
      (u v : MPoint P L Λ ⊕ MLine φ Λ),
      ((∃ a b, u = .inl a ∧ v = .inl b) ∨ (∃ a b, u = .inr a ∧ v = .inr b)) ∧
      (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist u v ≤ 2 ∧
      ¬ ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk u v,
        w.length = 2 := by
  let _ : Membership (Fin 3) (Fin 3) := ⟨fun b p ↦ p ≠ b⟩
  have hmem : ∀ a b : Fin 3, a ∈ b ↔ a ≠ b := fun _ _ ↦ Iff.rfl
  have hLS : IsLinearSpace (Fin 3) (Fin 3) :=
    { existsUnique_line := fun {p₁ p₂} hp ↦ by
        simp only [hmem]
        fin_cases p₁ <;> fin_cases p₂ <;> simp at hp
        · exact ⟨2, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
        · exact ⟨1, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
        · exact ⟨2, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
        · exact ⟨0, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
        · exact ⟨1, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
        · exact ⟨0, by decide, fun l hl ↦ by fin_cases l <;> simp_all⟩
      two_le_pointsOn := fun l ↦ by
        simp only [hmem]
        fin_cases l
        · exact ⟨1, 2, by decide⟩
        · exact ⟨0, 2, by decide⟩
        · exact ⟨0, 1, by decide⟩
      exists_not_mem := ⟨0, 0, by simp [hmem]⟩ }
  let φ : FreeGroup (IncidenceEdge (Fin 3) (Fin 3)) →* Multiplicative (ZMod 2) := 1
  exact ⟨Fin 3, Fin 3, inferInstance, Multiplicative (ZMod 2), Multiplicative (ZMod 2),
    inferInstance, inferInstance, hLS, ⟨1⟩, φ, lemma4_literal_counterexample_general φ⟩

/-- Lemma 4, Case 2 (`main.tex:184`): if `d(x_p, x_q) ≤ 2` then `p = q` and `d(x_p, x_q) = 0`. -/
theorem lemma4_case2 {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) {p q : P}
    (hd : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
      (.inl (.x p)) (.inl (.x q)) ≤ 2) :
    p = q ∧ (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
      (.inl (.x p)) (.inl (.x q)) = 0 := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  have hreach : G'.Reachable (.inl (.x p)) (.inl (.x q)) :=
    SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hd (by decide)).ne
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
  have heven : Even w.length := Configuration.even_length_walk_leviGraph_inl_inl w
  have hle : w.length ≤ 2 := Nat.cast_le.mp (hw.symm ▸ hd)
  rcases Nat.even_iff.mp heven with hmod
  have hcases : w.length = 0 ∨ w.length = 2 := by omega
  rcases hcases with h0 | h2
  · obtain rfl := MPoint.x_inj.mp (Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero h0))
    simp
  · obtain ⟨ha, hb⟩ := walk_length_two_elim w h2
    rcases hm : w.getVert 1 with u | ⟨r, lam⟩
    · rw [hm] at ha; exact False.elim ha
    · rw [hm, adj_x_mk_iff] at ha
      rw [hm, adj_mk_x_iff] at hb
      obtain rfl := ha.trans hb.symm
      simp

variable {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
  [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
  (φ : FreeGroup (IncidenceEdge P L) →* G)

private lemma lemma4_inr {u v : MLine φ Λ}
    (hd : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist (.inr u) (.inr v) = 2) :
    ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk (.inr u) (.inr v),
      w.length = 2 := by
  obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hd
  refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
  rcases u with ⟨p, lam⟩
  rcases v with ⟨q, mu⟩
  have hne : (⟨p, lam⟩ : MLine φ Λ) ≠ ⟨q, mu⟩ := fun h ↦ by
    rw [h, SimpleGraph.edist_self] at hd
    exact absurd hd (by decide)
  obtain ⟨ha₀, hb₀⟩ := walk_length_two_elim w₀ hw₀
  obtain ⟨ha, hb⟩ := walk_length_two_elim w hw
  rcases hm₀ : w₀.getVert 1 with u₀ | l₀
  swap; · rw [hm₀] at ha₀; exact False.elim ha₀
  rcases hm : w.getVert 1 with u₁ | l₁
  swap; · rw [hm] at ha; exact False.elim ha
  rw [hm₀] at ha₀ hb₀
  rw [hm] at ha hb
  by_cases hpq : p = q
  · subst hpq
    have hlm : lam ≠ mu := fun h ↦ hne (by subst h; rfl)
    rcases u₀ with r₀ | ⟨b₀, nu₀⟩
    · rw [adj_mk_x_iff] at ha₀
      have hr₀ : r₀ = p := ha₀
      subst r₀
      rcases u₁ with r₁ | ⟨b₁, nu₁⟩
      · rw [adj_mk_x_iff] at ha
        have hr₁ : r₁ = p := ha
        subst r₁
        exact walk_length_two_ext hw hw₀ (hm.trans hm₀.symm)
      · rw [adj_mk_y_iff] at ha
        rw [adj_y_mk_iff] at hb
        obtain ⟨hp₁, hlam₁⟩ := ha
        obtain ⟨_, hmu₁⟩ := hb
        exact False.elim (hlm (hlam₁.symm.trans hmu₁))
    · rw [adj_mk_y_iff] at ha₀
      rw [adj_y_mk_iff] at hb₀
      obtain ⟨_, hlam₀⟩ := ha₀
      obtain ⟨_, hmu₀⟩ := hb₀
      exact False.elim (hlm (hlam₀.symm.trans hmu₀))
  · rcases u₀ with r₀ | ⟨b₀, nu₀⟩
    · rw [adj_mk_x_iff] at ha₀
      rw [adj_x_mk_iff] at hb₀
      exact False.elim (hpq (ha₀.symm.trans hb₀))
    · rcases u₁ with r₁ | ⟨b₁, nu₁⟩
      · rw [adj_mk_x_iff] at ha
        rw [adj_x_mk_iff] at hb
        exact False.elim (hpq (ha.symm.trans hb))
      · rw [adj_mk_y_iff] at ha₀ ha
        rw [adj_y_mk_iff] at hb₀ hb
        obtain ⟨hpb₀, hlam₀⟩ := ha₀
        obtain ⟨hqb₀, _⟩ := hb₀
        obtain ⟨hpb₁, hlam₁⟩ := ha
        obtain ⟨hqb₁, _⟩ := hb
        have hb_eq : b₁ = b₀ :=
          Configuration.PartialLinear.eq_of_ne_point hpq hpb₁ hqb₁ hpb₀ hqb₀
        subst hb_eq
        have hnu_eq : nu₁ = nu₀ := by
          have hinv := congrArg ((φ (FreeGroup.of ⟨(b₁, p), hpb₁⟩))⁻¹ • ·)
            (hlam₁.trans hlam₀.symm)
          simpa [inv_smul_smul] using hinv
        subst hnu_eq
        exact walk_length_two_ext hw hw₀ (hm.trans hm₀.symm)

private lemma lemma4_inl {u v : MPoint P L Λ}
    (hd : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist (.inl u) (.inl v) = 2) :
    ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk (.inl u) (.inl v),
      w.length = 2 := by
  obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hd
  refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
  have huv : u ≠ v := fun h ↦ by
    rw [h, SimpleGraph.edist_self] at hd
    exact absurd hd (by decide)
  obtain ⟨ha₀, hb₀⟩ := walk_length_two_elim w₀ hw₀
  obtain ⟨ha, hb⟩ := walk_length_two_elim w hw
  rcases hm₀ : w₀.getVert 1 with u₀ | ⟨p₀, nu₀⟩
  · rw [hm₀] at ha₀; exact False.elim ha₀
  rcases hm : w.getVert 1 with u₁ | ⟨p₁, nu₁⟩
  · rw [hm] at ha; exact False.elim ha
  rw [hm₀] at ha₀ hb₀
  rw [hm] at ha hb
  rcases u with p | ⟨b, lam⟩ <;> rcases v with q | ⟨b', mu⟩
  · rw [adj_x_mk_iff] at ha₀ ha
    rw [adj_mk_x_iff] at hb₀ hb
    exact False.elim (huv (by congr 1; exact ha₀.trans hb₀.symm))
  · rw [adj_x_mk_iff] at ha₀ ha
    rw [adj_mk_y_iff] at hb₀ hb
    obtain rfl : p = p₀ := ha₀
    obtain rfl : p = p₁ := ha
    obtain ⟨_, hnu₀⟩ := hb₀
    obtain ⟨_, hnu₁⟩ := hb
    have hnu : nu₁ = nu₀ := hnu₁.symm.trans hnu₀
    subst hnu
    exact walk_length_two_ext hw hw₀ (hm.trans hm₀.symm)
  · rw [adj_y_mk_iff] at ha₀ ha
    rw [adj_mk_x_iff] at hb₀ hb
    obtain rfl : q = p₀ := hb₀
    obtain rfl : q = p₁ := hb
    obtain ⟨_, hnu₀⟩ := ha₀
    obtain ⟨_, hnu₁⟩ := ha
    have hnu : nu₁ = nu₀ := hnu₁.symm.trans hnu₀
    subst hnu
    exact walk_length_two_ext hw hw₀ (hm.trans hm₀.symm)
  · rw [adj_y_mk_iff] at ha₀ ha
    rw [adj_mk_y_iff] at hb₀ hb
    by_cases hbb' : b = b'
    · subst hbb'
      obtain ⟨hpb₀, hlam₀⟩ := ha₀
      obtain ⟨_, hmu₀⟩ := hb₀
      have hlam_eq : lam = mu := by
        have hinv := congrArg ((φ (FreeGroup.of ⟨(b, p₀), hpb₀⟩))⁻¹ • ·)
          (hlam₀.trans hmu₀.symm)
        simpa [inv_smul_smul] using hinv
      exact False.elim (huv (by subst hlam_eq; rfl))
    · obtain ⟨hp₀b, hlam₀⟩ := ha₀
      obtain ⟨hp₀b', _⟩ := hb₀
      obtain ⟨hp₁b, hlam₁⟩ := ha
      obtain ⟨hp₁b', _⟩ := hb
      have hp_eq : p₁ = p₀ :=
        (Configuration.PartialLinear.eq_or_eq hp₁b hp₀b hp₁b' hp₀b').resolve_right hbb'
      subst hp_eq
      have hnu_eq : nu₁ = nu₀ := hlam₁.symm.trans hlam₀
      subst hnu_eq
      exact walk_length_two_ext hw hw₀ (hm.trans hm₀.symm)

/-- Sharp repair of Lemma 4 (`main.tex:173-175`): if same-type vertices `u, v` satisfy
`d(u, v) = 2`, then there is a unique `2`-chain in `M(Γ, φ)` from `u` to `v`. -/
theorem lemma4 {u v : MPoint P L Λ ⊕ MLine φ Λ}
    (hsame : (∃ a b, u = .inl a ∧ v = .inl b) ∨ (∃ a b, u = .inr a ∧ v = .inr b))
    (hd : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist u v = 2) :
    ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk u v, w.length = 2 := by
  rcases hsame with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · exact lemma4_inl φ hd
  · exact lemma4_inr φ hd

/-- Equivalent sharp form of Lemma 4: for distinct same-type vertices `u ≠ v` with
`d(u, v) ≤ 2`, we have `d(u, v) = 2` and a unique `2`-chain from `u` to `v`. -/
theorem lemma4_of_ne_of_le {u v : MPoint P L Λ ⊕ MLine φ Λ}
    (hsame : (∃ a b, u = .inl a ∧ v = .inl b) ∨ (∃ a b, u = .inr a ∧ v = .inr b))
    (hne : u ≠ v)
    (hd : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist u v ≤ 2) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist u v = 2 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk u v, w.length = 2 := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  have hreach : G'.Reachable u v :=
    SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hd (by decide)).ne
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_edist
  have heven : Even w.length := by
    rcases hsame with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · exact Configuration.even_length_walk_leviGraph_inl_inl w
    · exact Configuration.even_length_walk_leviGraph_inr_inr w
  have hne0 : w.length ≠ 0 := fun h0 ↦
    hne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  have hle : w.length ≤ 2 := Nat.cast_le.mp (hw.symm ▸ hd)
  have hlen2 : w.length = 2 := by obtain ⟨k, hk⟩ := heven; omega
  have hed2 : G'.edist u v = 2 := by rw [← hw, hlen2]; rfl
  exact ⟨hed2, lemma4 φ hsame hed2⟩

end Lemma4

end Papers.arxiv_2502_01805

end
