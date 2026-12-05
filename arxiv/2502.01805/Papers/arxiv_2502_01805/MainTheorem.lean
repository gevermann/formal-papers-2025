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

public import Papers.arxiv_2502_01805.Distances
public import Mathlib.Algebra.Group.Action.Pretransitive

/-!
# Characterization of Generalized Quadrangles via `ρ_{b,p,λ}` and Regular Actions

Formalizes Theorem 5 and Proposition 6 from Subsection 1.2 of the source paper.

## Main declarations

- `Papers.«arxiv-2502.01805».theorem5_iff`: `M(Γ, φ)` is a (weak) generalized quadrangle if and
  only if every `ρ_{b,p,λ}` (`p ∉ b`) is bijective.
- `Papers.«arxiv-2502.01805».isOvoid_range_x`: `X = { x_p | p ∈ P }` is an ovoid of `M(Γ, φ)`.
- `Papers.«arxiv-2502.01805».theorem5_item2_equiv`,
  `Papers.«arxiv-2502.01805».theorem5_item2_card_lift`,
  `Papers.«arxiv-2502.01805».theorem5_item2_card`,
  `Papers.«arxiv-2502.01805».theorem5_item2_steiner_exists`,
  `Papers.«arxiv-2502.01805».theorem5_item2_steiner`: when `M(Γ, φ)` is a generalized quadrangle,
  every block `P_b` is equinumerous with `Λ` and `(P, L)` is a Steiner system.
- `Papers.«arxiv-2502.01805».theorem5_item3_finite`: when `P` is finite and `M(Γ, φ)` is a
  generalized quadrangle, `Λ` is finite (`v = |P| ≥ 3`, `k = |Λ| ≥ 2`) and `M(Γ, φ)` has uniform
  line size `1 + (v - 1) / (k - 1)` and uniform point degree `1 + (k - 1)`.
- `Papers.«arxiv-2502.01805».prop6_bijective_iff`: for a regular action of `G` on `Λ`,
  `ρ_{b,p,λ}` is bijective if and only if `ρ_{b,p}` is bijective.

## Source correspondence

- `main.tex` (`arXiv:2502.01805v1`), Subsection 1.2:
  - Theorem 5 (`main.tex:193-230`): `theorem5_iff`, `isOvoid_range_x`, `theorem5_item2_equiv`,
    `theorem5_item2_card_lift`, `theorem5_item2_card`, `theorem5_item2_steiner_exists`,
    `theorem5_item2_steiner`, `theorem5_item3_finite`.
  - Proposition 6 (`main.tex:236-258`): `prop6_injective_iff`, `prop6_surjective_iff`,
    `prop6_bijective_iff`.

## Formalization notes

Theorem 5 uses the sharp `edist = 2` form of Lemma 4 (`lemma4`) rather than the literal
`edist ≤ 2` statement; see `Papers/arxiv-2502.01805/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2502_01805

universe u v w z

/-! ### Theorem 5: Bijectivity characterization and structural consequences -/

section Theorem5

private noncomputable def walkOfRhoWitness {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    {b : L} {p : P} (hp : p ∉ b) (lam mu : Λ)
    (q : {q : P // q ∈ b}) (hq : rhoAct φ b p hp lam q = mu) :
    { w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.y b lam)) (.inr ⟨p, mu⟩) //
      w.length = 3 ∧
      w.getVert 1 = .inr ⟨q.1, φ (FreeGroup.of ⟨(b, q.1), q.2⟩) • lam⟩ } := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  have hpq : p ≠ q.1 := fun h ↦ hp (h ▸ q.2)
  let b' : L := IsLinearSpace.lineThrough (L := L) hpq
  have hpb' : p ∈ b' := IsLinearSpace.mem_lineThrough_left (L := L) hpq
  have hqb' : q.1 ∈ b' := IsLinearSpace.mem_lineThrough_right (L := L) hpq
  let lam₁ : Λ := φ (FreeGroup.of ⟨(b, q.1), q.2⟩) • lam
  let lam₂ : Λ := (φ (FreeGroup.of ⟨(b', q.1), hqb'⟩))⁻¹ • lam₁
  have h01 : G'.Adj (.inl (.y b lam)) (.inr ⟨q.1, lam₁⟩) := ⟨q.2, rfl⟩
  have h12 : G'.Adj (.inr ⟨q.1, lam₁⟩) (.inl (.y b' lam₂)) :=
    ⟨hqb', by simp [lam₂, smul_inv_smul]⟩
  have h23 : G'.Adj (.inl (.y b' lam₂)) (.inr ⟨p, mu⟩) := by
    refine ⟨hpb', ?_⟩
    calc φ (FreeGroup.of ⟨(b', p), hpb'⟩) • lam₂
        = (φ (FreeGroup.of ⟨(b', p), hpb'⟩) * (φ (FreeGroup.of ⟨(b', q.1), hqb'⟩))⁻¹ *
            φ (FreeGroup.of ⟨(b, q.1), q.2⟩)) • lam := by
          simp [lam₂, lam₁, mul_smul]
      _ = rho φ b p hp q • lam := by rw [← rho_eq φ b p hp q hpb' hqb']
      _ = mu := hq
  exact ⟨.cons h01 (.cons h12 (.cons h23 .nil)), rfl, rfl⟩

private lemma rhoWitness_of_walk {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    {b : L} {p : P} (hp : p ∉ b) (lam mu : Λ)
    (w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
      (.inl (.y b lam)) (.inr ⟨p, mu⟩)) (hw : w.length = 3) :
    ∃ (q : {q : P // q ∈ b}),
      rhoAct φ b p hp lam q = mu ∧
      w.getVert 1 = .inr ⟨q.1, φ (FreeGroup.of ⟨(b, q.1), q.2⟩) • lam⟩ ∧
      ∃ (hpq : p ≠ q.1) (hqb' : q.1 ∈ IsLinearSpace.lineThrough (L := L) hpq),
        w.getVert 2 = .inl (.y (IsLinearSpace.lineThrough (L := L) hpq)
          ((φ (FreeGroup.of ⟨(IsLinearSpace.lineThrough (L := L) hpq, q.1), hqb'⟩))⁻¹ •
            (φ (FreeGroup.of ⟨(b, q.1), q.2⟩) • lam))) := by
  obtain ⟨ha, hb, hc⟩ := walk_length_three_elim w hw
  rcases h1 : w.getVert 1 with u₁ | ⟨q', lam₁'⟩
  · rw [h1] at ha; exact False.elim ha
  · rw [h1, adj_y_mk_iff] at ha
    obtain ⟨hq'b, hlam₁'⟩ := ha
    have hpq : p ≠ q' := fun h ↦ hp (h ▸ hq'b)
    rcases h2 : w.getVert 2 with u₂ | l₂
    · rw [h1, h2] at hb
      rw [h2] at hc
      rcases u₂ with r | ⟨b'', lam₂'⟩
      · rw [adj_mk_x_iff] at hb
        rw [adj_x_mk_iff] at hc
        exact False.elim (hpq (hc.symm.trans hb))
      · rw [adj_mk_y_iff] at hb
        rw [adj_y_mk_iff] at hc
        obtain ⟨hq'b'', hlam₁''⟩ := hb
        obtain ⟨hpb'', hmu'⟩ := hc
        let b' : L := IsLinearSpace.lineThrough (L := L) hpq
        have hb'' : b'' = b' :=
          IsLinearSpace.lineThrough_eq hpq hpb'' hq'b''
        subst hb''
        have hlam₂' : lam₂' =
            (φ (FreeGroup.of ⟨(b', q'), hq'b''⟩))⁻¹ • (φ (FreeGroup.of ⟨(b, q'), hq'b⟩) • lam) := by
          have := congrArg ((φ (FreeGroup.of ⟨(b', q'), hq'b''⟩))⁻¹ • ·)
            (hlam₁''.trans hlam₁'.symm)
          simpa [inv_smul_smul] using this
        refine ⟨⟨q', hq'b⟩, ?_, by rw [hlam₁'], hpq, hq'b'', by rw [hlam₂']⟩
        calc rhoAct φ b p hp lam ⟨q', hq'b⟩
            = (φ (FreeGroup.of ⟨(b', p), hpb''⟩) * (φ (FreeGroup.of ⟨(b', q'), hq'b''⟩))⁻¹ *
                φ (FreeGroup.of ⟨(b, q'), hq'b⟩)) • lam := by
              rw [rhoAct_apply, rho_eq φ b p hp ⟨q', hq'b⟩ hpb'' hq'b'']
          _ = φ (FreeGroup.of ⟨(b', p), hpb''⟩) • lam₂' := by
              simp [hlam₂', mul_smul]
          _ = mu := hmu'
    · rw [h2] at hc; exact False.elim hc

private lemma missing_case_walk {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    {b : L} {p : P} (hp : p ∉ b) (lam mu : Λ)
    (hbij : Function.Bijective (rhoAct φ b p hp lam)) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist
        (.inl (.y b lam)) (.inr ⟨p, mu⟩) = 3 ∧
      ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk
        (.inl (.y b lam)) (.inr ⟨p, mu⟩), w.length = 3 := by
  obtain ⟨q, hq⟩ := hbij.2 mu
  obtain ⟨w₀, hw₀_len, hw₀_v1⟩ := walkOfRhoWitness φ hp lam mu q hq
  have hnot : MPoint.y b lam ∉ (⟨p, mu⟩ : MLine φ Λ) := fun ⟨hmem, _⟩ ↦ hp hmem
  refine ⟨edist_eq_three_of_walk_of_not_adj hnot w₀ hw₀_len, ⟨w₀, hw₀_len, fun w hw ↦ ?_⟩⟩
  obtain ⟨q', hq', hv₁, hpq', hqb', hv₂⟩ := rhoWitness_of_walk φ hp lam mu w hw
  have hqq' : q' = q := hbij.1 (hq'.trans hq.symm)
  subst hqq'
  obtain ⟨q₀, hq₀, hv₁₀, hpq₀, hqb₀, hv₂₀⟩ := rhoWitness_of_walk φ hp lam mu w₀ hw₀_len
  have hq₀_eq : q₀ = q' := hbij.1 (hq₀.trans hq'.symm)
  subst hq₀_eq
  exact walk_length_three_ext hw hw₀_len (hv₁.trans hv₁₀.symm) (hv₂.trans hv₂₀.symm)

private lemma exists_adj_mVertex {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (v : MPoint P L Λ ⊕ MLine φ Λ) :
    ∃ v' : MPoint P L Λ ⊕ MLine φ Λ,
      ((∃ a, v' = .inl a) ∧ (∃ b, v = .inr b) ∨ (∃ a, v' = .inr a) ∧ (∃ b, v = .inl b)) ∧
        (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Adj v' v := by
  rcases v with u | ⟨p, lam⟩
  · rcases u with p | ⟨b, lam⟩
    · obtain ⟨lam₀⟩ := ‹Nonempty Λ›
      exact ⟨.inr ⟨p, lam₀⟩, Or.inr ⟨⟨⟨p, lam₀⟩, rfl⟩, ⟨.x p, rfl⟩⟩, rfl⟩
    · obtain ⟨q, _, _, hqb, _⟩ := IsLinearSpace.two_le_pointsOn (P := P) b
      exact ⟨.inr ⟨q, φ (FreeGroup.of ⟨(b, q), hqb⟩) • lam⟩,
        Or.inr ⟨⟨⟨q, _⟩, rfl⟩, ⟨.y b lam, rfl⟩⟩, ⟨hqb, rfl⟩⟩
  · exact ⟨.inl (.x p), Or.inl ⟨⟨.x p, rfl⟩, ⟨⟨p, lam⟩, rfl⟩⟩, rfl⟩

private lemma existsUnique_walk_opp_of_lt_four {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hbij : ∀ (p : P) (b : L) (hp : p ∉ b) (lam : Λ),
      Function.Bijective (rhoAct φ b p hp lam))
    (u : MPoint P L Λ) (v : MLine φ Λ) :
    (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist (.inl u) (.inr v) ≤ 3 ∧
      (∀ ⦃k : ℕ⦄, k < 4 →
        (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).edist (.inl u) (.inr v) = k →
        ∃! w : (Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)).Walk (.inl u) (.inr v),
          w.length = k) := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  rcases u with p | ⟨b, lam⟩
  · rcases v with ⟨q, mu⟩
    by_cases hpq : p = q
    · obtain ⟨hed, huniq⟩ := lemma3_item1 φ hpq mu
      refine ⟨hed.le.trans (by decide), fun k hk hdek ↦ ?_⟩
      have hk1 : k = 1 := Nat.cast_injective (hdek.symm.trans hed)
      subst hk1
      exact huniq
    · obtain ⟨hed, huniq⟩ := lemma3_item2 φ hpq mu
      refine ⟨hed.le, fun k hk hdek ↦ ?_⟩
      have hk3 : k = 3 := Nat.cast_injective (hdek.symm.trans hed)
      subst hk3
      exact huniq
  · rcases v with ⟨p, mu⟩
    by_cases hpb : p ∈ b
    · by_cases hmu : mu = φ (FreeGroup.of ⟨(b, p), hpb⟩) • lam
      · obtain ⟨hed, huniq⟩ := lemma3_item3 φ hpb hmu
        refine ⟨hed.le.trans (by decide), fun k hk hdek ↦ ?_⟩
        have hk1 : k = 1 := Nat.cast_injective (hdek.symm.trans hed)
        subst hk1
        exact huniq
      · obtain ⟨hed, huniq⟩ := lemma3_item4 φ hpb hmu
        refine ⟨hed.le, fun k hk hdek ↦ ?_⟩
        have hk3 : k = 3 := Nat.cast_injective (hdek.symm.trans hed)
        subst hk3
        exact huniq
    · obtain ⟨hed, huniq⟩ := missing_case_walk φ hpb lam mu (hbij p b hpb lam)
      refine ⟨hed.le, fun k hk hdek ↦ ?_⟩
      have hk3 : k = 3 := Nat.cast_injective (hdek.symm.trans hed)
      subst hk3
      exact huniq

private lemma existsUnique_walk_reverse {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (h : ∃! w : G.Walk u v, w.length = k) : ∃! w : G.Walk v u, w.length = k := by
  obtain ⟨w₀, hw₀, huniq⟩ := h
  refine ⟨w₀.reverse, by simp [hw₀], fun w hw ↦ ?_⟩
  have hrev := huniq w.reverse (by simp [hw])
  simpa using congrArg SimpleGraph.Walk.reverse hrev

/-- **Theorem 5** (`main.tex:193-195`): for an incidence gain graph `(Γ, φ)` over a linear space
`(P, L)` and nonempty `G`-set `Λ`, `M(Γ, φ)` is a (weak) generalized quadrangle if and only if
every map `ρ_{b,p,λ}` (`p ∉ b`, `λ ∈ Λ`) is bijective. -/
theorem theorem5_iff {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ) ↔
      ∀ (p : P) (b : L) (hp : p ∉ b) (lam : Λ), Function.Bijective (rhoAct φ b p hp lam) := by
  let G' := Configuration.leviGraph (MPoint P L Λ) (MLine φ Λ)
  constructor
  · intro hGQ p b hp lam
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun mu ↦ ?_⟩
    · have hed : G'.edist (.inl (.y b lam)) (.inr ⟨p, rhoAct φ b p hp lam q₁⟩) = 3 := by
        have hed4 := hGQ.edist_le (.inl (.y b lam)) (.inr ⟨p, rhoAct φ b p hp lam q₁⟩)
        have hreach : G'.Reachable (.inl (.y b lam)) (.inr ⟨p, rhoAct φ b p hp lam q₁⟩) :=
          SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hed4 (by decide)).ne
        obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_edist
        have hodd := Configuration.odd_length_walk_leviGraph_inl_inr w₀
        have hne1 : w₀.length ≠ 1 := fun h1 ↦ hp (w₀.adj_of_length_eq_one h1).1
        have hle4 : w₀.length ≤ 4 := Nat.cast_le.mp (hw₀.symm ▸ hed4)
        have hlen3 : w₀.length = 3 := by obtain ⟨k, hk⟩ := hodd; omega
        rw [← hw₀, hlen3]; rfl
      obtain ⟨_, _, huniq⟩ := hGQ.existsUnique_walk_of_edist_eq (k := 3) (by decide) hed
      obtain ⟨w₁, hw₁_len, hw₁_v1⟩ := walkOfRhoWitness φ hp lam _ q₁ rfl
      obtain ⟨w₂, hw₂_len, hw₂_v1⟩ := walkOfRhoWitness φ hp lam _ q₂ hq.symm
      have heq : w₁ = w₂ := (huniq w₁ hw₁_len).trans (huniq w₂ hw₂_len).symm
      have hv := congrArg (fun p : G'.Walk _ _ ↦ p.getVert 1) heq
      rw [hw₁_v1, hw₂_v1] at hv
      have hpt := congrArg (fun x : MPoint P L Λ ⊕ MLine φ Λ ↦ match x with
        | .inr l => some l.point
        | .inl _ => none) hv
      exact Subtype.ext (by simpa using hpt)
    · have hed : G'.edist (.inl (.y b lam)) (.inr ⟨p, mu⟩) = 3 := by
        have hed4 := hGQ.edist_le (.inl (.y b lam)) (.inr ⟨p, mu⟩)
        have hreach : G'.Reachable (.inl (.y b lam)) (.inr ⟨p, mu⟩) :=
          SimpleGraph.reachable_of_edist_ne_top (lt_of_le_of_lt hed4 (by decide)).ne
        obtain ⟨w₀, hw₀⟩ := hreach.exists_walk_length_eq_edist
        have hodd := Configuration.odd_length_walk_leviGraph_inl_inr w₀
        have hne1 : w₀.length ≠ 1 := fun h1 ↦ hp (w₀.adj_of_length_eq_one h1).1
        have hle4 : w₀.length ≤ 4 := Nat.cast_le.mp (hw₀.symm ▸ hed4)
        have hlen3 : w₀.length = 3 := by obtain ⟨k, hk⟩ := hodd; omega
        rw [← hw₀, hlen3]; rfl
      obtain ⟨w, hw, _⟩ := hGQ.existsUnique_walk_of_edist_eq (k := 3) (by decide) hed
      obtain ⟨q, hq, _⟩ := rhoWitness_of_walk φ hp lam mu w hw
      exact ⟨q, hq⟩
  · intro hbij
    refine
      { toIsIncidenceStructure := inferInstance
        three_le_gonality := by decide
        edist_le := fun u v ↦ ?_
        existsUnique_walk_of_edist_eq := fun {u v k} hk hdek ↦ ?_ }
    · rcases u with u | u <;> rcases v with v | v
      · obtain ⟨v', hv', hadj⟩ := exists_adj_mVertex φ (.inl v)
        rcases hv' with ⟨⟨_, _⟩, ⟨_, hcontra⟩⟩ | ⟨⟨l, rfl⟩, -⟩
        · simp at hcontra
        · have h3 := (existsUnique_walk_opp_of_lt_four φ hbij u l).1
          have h1 : G'.edist (.inr l) (.inl v) ≤ 1 := (hadj.toWalk.edist_le).trans (by simp)
          exact (SimpleGraph.edist_triangle).trans
            ((add_le_add h3 h1).trans (by decide))
      · exact (existsUnique_walk_opp_of_lt_four φ hbij u v).1.trans (by decide)
      · rw [SimpleGraph.edist_comm]
        exact (existsUnique_walk_opp_of_lt_four φ hbij v u).1.trans (by decide)
      · obtain ⟨v', hv', hadj⟩ := exists_adj_mVertex φ (.inr v)
        rcases hv' with ⟨⟨m, rfl⟩, -⟩ | ⟨⟨_, _⟩, ⟨_, hcontra⟩⟩
        · have h3 : G'.edist (.inr u) (.inl m) ≤ 3 := by
            rw [SimpleGraph.edist_comm]
            exact (existsUnique_walk_opp_of_lt_four φ hbij m u).1
          have h1 : G'.edist (.inl m) (.inr v) ≤ 1 := (hadj.toWalk.edist_le).trans (by simp)
          exact (SimpleGraph.edist_triangle).trans
            ((add_le_add h3 h1).trans (by decide))
        · simp at hcontra
    · interval_cases k
      · obtain rfl := SimpleGraph.edist_eq_zero_iff.mp hdek
        exact ⟨.nil, rfl, fun w hw ↦ walk_length_zero_unique w .nil hw rfl⟩
      · obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hdek
        exact existsUnique_walk_length_one_of_adj (w₀.adj_of_length_eq_one hw₀)
      · obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hdek
        have hsame : (∃ a b, u = .inl a ∧ v = .inl b) ∨ (∃ a b, u = .inr a ∧ v = .inr b) := by
          rcases u with a | a <;> rcases v with b | b
          · exact Or.inl ⟨a, b, rfl, rfl⟩
          · exact False.elim (by
              have hodd := Configuration.odd_length_walk_leviGraph_inl_inr w₀
              rw [hw₀] at hodd; exact absurd hodd (by decide))
          · exact False.elim (by
              have hodd := Configuration.odd_length_walk_leviGraph_inr_inl w₀
              rw [hw₀] at hodd; exact absurd hodd (by decide))
          · exact Or.inr ⟨a, b, rfl, rfl⟩
        exact lemma4 φ hsame hdek
      · rcases u with u | u <;> rcases v with v | v
        · obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hdek
          have heven := Configuration.even_length_walk_leviGraph_inl_inl w₀
          rw [hw₀] at heven; exact absurd heven (by decide)
        · exact (existsUnique_walk_opp_of_lt_four φ hbij u v).2 (by decide) hdek
        · rw [SimpleGraph.edist_comm] at hdek
          exact existsUnique_walk_reverse
            ((existsUnique_walk_opp_of_lt_four φ hbij v u).2 (by decide) hdek)
        · obtain ⟨w₀, hw₀⟩ := exists_walk_of_edist_eq hdek
          have heven := Configuration.even_length_walk_leviGraph_inr_inr w₀
          rw [hw₀] at heven; exact absurd heven (by decide)

/-- **Theorem 5, Item 1** (`main.tex:196, 225`): the point-type subset `X = { x_p | p ∈ P }`
is always an ovoid of `M(Γ, φ)`. -/
theorem isOvoid_range_x {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) :
    IsOvoid (MPoint P L Λ) (MLine φ Λ) (Set.range MPoint.x) := by
  intro ⟨p, lam⟩
  refine ⟨.x p, ⟨⟨p, rfl⟩, rfl⟩, ?_⟩
  rintro u ⟨⟨q, rfl⟩, hmem⟩
  have hqp : q = p := hmem
  rw [hqp]

/-- **Theorem 5, Item 2 (equivalences)** (`main.tex:197`): when `M(Γ, φ)` is a generalized
quadrangle, for every line `b : L`, the point fiber `{q : P // q ∈ b}` is equinumerous with `Λ`. -/
theorem theorem5_item2_equiv {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) (b : L) :
    Nonempty ({q : P // q ∈ b} ≃ Λ) := by
  obtain ⟨p, hp⟩ := Configuration.Nondegenerate.exists_point (P := P) b
  obtain ⟨lam⟩ := ‹Nonempty Λ›
  exact ⟨Equiv.ofBijective _ ((theorem5_iff φ).mp hGQ p b hp lam)⟩

/-- **Theorem 5, Item 2 (universe-lifted cardinality)** (`main.tex:197`): when `M(Γ, φ)` is a
generalized quadrangle, every line `b : L` satisfies
`Cardinal.lift.{w} (Cardinal.mk {q : P // q ∈ b}) = Cardinal.lift.{u} (Cardinal.mk Λ)`. -/
theorem theorem5_item2_card_lift {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) (b : L) :
    Cardinal.lift.{w} (Cardinal.mk {q : P // q ∈ b}) = Cardinal.lift.{u} (Cardinal.mk Λ) := by
  obtain ⟨e⟩ := theorem5_item2_equiv φ hGQ b
  exact Cardinal.lift_mk_eq'.mpr ⟨e⟩

/-- **Theorem 5, Item 2 (same-universe cardinality)** (`main.tex:197`): when `P` and `Λ` share a
universe `u` and `M(Γ, φ)` is a generalized quadrangle, every line `b : L` satisfies `#P_b = #Λ`. -/
theorem theorem5_item2_card {P : Type u} {L : Type v} {G : Type z} {Λ : Type u}
    [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) (b : L) :
    Cardinal.mk {q : P // q ∈ b} = Cardinal.mk Λ := by
  obtain ⟨e⟩ := theorem5_item2_equiv φ hGQ b
  exact Cardinal.mk_congr e

/-- **Theorem 5, Item 2 (Steiner system, arbitrary universes)** (`main.tex:197`): when `M(Γ, φ)`
is a generalized quadrangle, `(P, L)` is a Steiner system `S(2, #P, k)` with `k` lifted-equal to
`#Λ`. -/
theorem theorem5_item2_steiner_exists {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [hLS : IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) :
    ∃ k : Cardinal.{u}, IsSteinerSystem P L (Cardinal.mk P) k ∧
      Cardinal.lift.{w} k = Cardinal.lift.{u} (Cardinal.mk Λ) := by
  obtain ⟨b₀⟩ := hLS.instIsIncidenceStructure.nonempty_lines
  refine ⟨Cardinal.mk {q : P // q ∈ b₀}, ⟨hLS, rfl, fun b ↦ ?_⟩,
    theorem5_item2_card_lift φ hGQ b₀⟩
  obtain ⟨eb⟩ := theorem5_item2_equiv φ hGQ b
  obtain ⟨eb₀⟩ := theorem5_item2_equiv φ hGQ b₀
  exact Cardinal.mk_congr (eb.trans eb₀.symm)

/-- **Theorem 5, Item 2 (Steiner system, same universe)** (`main.tex:197`): when `P` and `Λ`
share a universe `u` and `M(Γ, φ)` is a generalized quadrangle, `(P, L)` is an `S(2, #P, #Λ)`
Steiner system. -/
theorem theorem5_item2_steiner {P : Type u} {L : Type v} {G : Type z} {Λ : Type u}
    [Membership P L] [Group G] [MulAction G Λ] [hLS : IsLinearSpace P L] [Nonempty Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) :
    IsSteinerSystem P L (Cardinal.mk P) (Cardinal.mk Λ) :=
  ⟨hLS, rfl, theorem5_item2_card φ hGQ⟩

private def mLinePointEquiv {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (z : MLine φ Λ) :
    {u : MPoint P L Λ // u ∈ z} ≃ Unit ⊕ {b : L // z.point ∈ b} where
  toFun
    | ⟨.x p, hp⟩ => .inl ()
    | ⟨.y b lam, hy⟩ => .inr ⟨b, hy.1⟩
  invFun
    | .inl () => ⟨.x z.point, rfl⟩
    | .inr ⟨b, hpb⟩ => ⟨.y b ((φ (FreeGroup.of ⟨(b, z.point), hpb⟩))⁻¹ • z.label),
        ⟨hpb, by simp [smul_inv_smul]⟩⟩
  left_inv
    | ⟨.x p, hp⟩ => by
      rcases z with ⟨q, mu⟩
      have hqp : q = p := (hp : p = q).symm
      subst hqp
      rfl
    | ⟨.y b lam, ⟨hpb, hsm⟩⟩ => by
      rcases z with ⟨q, mu⟩
      apply Subtype.ext
      dsimp only
      congr 1
      have hinv := congrArg ((φ (FreeGroup.of ⟨(b, q), hpb⟩))⁻¹ • ·) hsm
      simpa [inv_smul_smul] using hinv.symm
  right_inv
    | .inl () => rfl
    | .inr ⟨b, hpb⟩ => rfl

private def mPointXLineEquiv {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (p : P) :
    {z : MLine φ Λ // MPoint.x p ∈ z} ≃ Λ where
  toFun z := z.1.label
  invFun lam := ⟨⟨p, lam⟩, rfl⟩
  left_inv z := by
    rcases z with ⟨⟨q, lam⟩, hmem⟩
    have hqp : q = p := (hmem : p = q).symm
    subst hqp
    rfl
  right_inv _ := rfl

private def mPointYLineEquiv {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G) (b : L) (lam : Λ) :
    {z : MLine φ Λ // MPoint.y b lam ∈ z} ≃ {p : P // p ∈ b} where
  toFun z := ⟨z.1.point, z.2.1⟩
  invFun p := ⟨⟨p.1, φ (FreeGroup.of ⟨(b, p.1), p.2⟩) • lam⟩, ⟨p.2, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨⟨p, mu⟩, ⟨hpb, hsm⟩⟩
    ext <;> simp [hsm]
  right_inv _ := rfl

/-- **Theorem 5, Item 3** (`main.tex:198, 229`): if `P` is finite and `M(Γ, φ)` is a generalized
quadrangle, then `Λ` is finite with `v = Nat.card P ≥ 3`, `k = Nat.card Λ ≥ 2`, `(k - 1) ∣ (v - 1)`,
every line of `M(Γ, φ)` is incident with `1 + (v - 1) / (k - 1)` points, and every point of
`M(Γ, φ)` is incident with `1 + (k - 1)` lines. -/
theorem theorem5_item3_finite {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
    [Membership P L] [Group G] [MulAction G Λ] [hLS : IsLinearSpace P L] [Nonempty Λ]
    [Finite P] (φ : FreeGroup (IncidenceEdge P L) →* G)
    (hGQ : IsWeakGeneralizedQuadrangle (MPoint P L Λ) (MLine φ Λ)) :
    Finite Λ ∧ 3 ≤ Nat.card P ∧ 2 ≤ Nat.card Λ ∧ (Nat.card Λ - 1) ∣ (Nat.card P - 1) ∧
      (∀ z : MLine φ Λ,
        Configuration.pointCount (MPoint P L Λ) z = 1 + (Nat.card P - 1) / (Nat.card Λ - 1)) ∧
      (∀ u : MPoint P L Λ,
        Configuration.lineCount (MLine φ Λ) u = 1 + (Nat.card Λ - 1)) := by
  classical
  obtain ⟨b₀⟩ := hLS.instIsIncidenceStructure.nonempty_lines
  obtain ⟨eb₀⟩ := theorem5_item2_equiv φ hGQ b₀
  have hfinLam : Finite Λ := Finite.of_equiv {q : P // q ∈ b₀} eb₀
  have hfinL : Finite L := IsLinearSpace.finite_lines_of_finite_points P L
  have hv3 : 3 ≤ Nat.card P := IsLinearSpace.three_le_natCard_points P L
  have hk2 : 2 ≤ Nat.card Λ := by
    obtain ⟨q₁, q₂, hq₁₂, hq₁, hq₂⟩ := hLS.two_le_pointsOn b₀
    have hlt : 1 < Nat.card {q : P // q ∈ b₀} := by
      cases nonempty_fintype {q : P // q ∈ b₀}
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, Subtype.coe_ne_coe.mp hq₁₂⟩
    rw [Nat.card_congr eb₀] at hlt
    omega
  have hpts : ∀ b : L, Configuration.pointCount P b = Nat.card Λ := fun b ↦ by
    obtain ⟨eb⟩ := theorem5_item2_equiv φ hGQ b
    simpa [Configuration.pointCount] using Nat.card_congr eb
  have hSteiner : Configuration.IsSteinerTwoDesign P L (Nat.card Λ) :=
    IsLinearSpace.toIsSteinerTwoDesign hpts
  have : Nonempty P := hLS.instIsIncidenceStructure.nonempty_points
  have hdvd : (Nat.card Λ - 1) ∣ (Nat.card P - 1) := by
    simpa using Configuration.IsBlockDesign.pred_dvd_card_pred_mul (P := P) (L := L)
      (k := Nat.card Λ) (m := 1) hk2
  have hrep : ∀ p : P, Configuration.lineCount L p = (Nat.card P - 1) / (Nat.card Λ - 1) :=
    fun p ↦ by
      simpa [Configuration.replicationNumber_def] using
        Configuration.IsBlockDesign.lineCount_eq_replicationNumber (P := P) (L := L)
          (k := Nat.card Λ) (m := 1) hk2 p
  refine ⟨hfinLam, hv3, hk2, hdvd, fun z ↦ ?_, fun u ↦ ?_⟩
  · rw [Configuration.pointCount, Nat.card_congr (mLinePointEquiv φ z), Nat.card_sum,
      Nat.card_unique, ← Configuration.lineCount, hrep z.point]
  · rcases u with p | ⟨b, lam⟩
    · rw [Configuration.lineCount, Nat.card_congr (mPointXLineEquiv φ p)]
      omega
    · obtain ⟨eb⟩ := theorem5_item2_equiv φ hGQ b
      rw [Configuration.lineCount, Nat.card_congr ((mPointYLineEquiv φ b lam).trans eb)]
      omega

end Theorem5

/-! ### Proposition 6: Regular group action equivalence -/

section Proposition6

variable {P : Type u} {L : Type v} {G : Type z} {Λ : Type w}
  [Membership P L] [Group G] [MulAction G Λ] [IsLinearSpace P L]

/-- **Proposition 6 (injectivity)** (`main.tex:241-247`): when `G` acts freely on `Λ`,
`ρ_{b,p,λ}` is injective if and only if `ρ_{b,p}` is injective. -/
theorem prop6_injective_iff [IsCancelSMul G Λ] (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (lam : Λ) :
    Function.Injective (rhoAct φ b p hp lam) ↔ Function.Injective (rho φ b p hp) := by
  constructor
  · intro hinj q₁ q₂ hq
    exact hinj (by simp [rhoAct_apply, hq])
  · intro hinj q₁ q₂ hq
    exact hinj (IsCancelSMul.right_cancel _ _ lam (by simpa [rhoAct_apply] using hq))

/-- **Proposition 6 (surjectivity)** (`main.tex:249-257`): when `G` acts regularly on `Λ`,
`ρ_{b,p,λ}` is surjective if and only if `ρ_{b,p}` is surjective. -/
theorem prop6_surjective_iff [IsCancelSMul G Λ] [MulAction.IsPretransitive G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (lam : Λ) :
    Function.Surjective (rhoAct φ b p hp lam) ↔ Function.Surjective (rho φ b p hp) := by
  constructor
  · intro hsurj g
    obtain ⟨q, hq⟩ := hsurj (g • lam)
    exact ⟨q, IsCancelSMul.right_cancel _ _ lam (by simpa [rhoAct_apply] using hq)⟩
  · intro hsurj mu
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G lam mu
    obtain ⟨q, hq⟩ := hsurj g
    exact ⟨q, by simp [rhoAct_apply, hq]⟩

/-- **Proposition 6** (`main.tex:236-258`): when `G` acts regularly on a nonempty set `Λ`,
`ρ_{b,p,λ}` is bijective if and only if `ρ_{b,p}` is bijective. -/
theorem prop6_bijective_iff [IsCancelSMul G Λ] [MulAction.IsPretransitive G Λ]
    (φ : FreeGroup (IncidenceEdge P L) →* G)
    (b : L) (p : P) (hp : p ∉ b) (lam : Λ) :
    Function.Bijective (rhoAct φ b p hp lam) ↔ Function.Bijective (rho φ b p hp) :=
  and_congr (prop6_injective_iff φ b p hp lam) (prop6_surjective_iff φ b p hp lam)

end Proposition6

end Papers.arxiv_2502_01805

end
