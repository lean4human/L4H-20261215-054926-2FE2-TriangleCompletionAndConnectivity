import Target

open SimpleGraph Relation

variable {n : ℕ} {G H : SimpleGraph (Fin n)}

lemma stepBack (h : fills 3 G H) {u v} (e : H.Adj u v) : G.Reachable u v := by
  obtain ⟨x,y,xy,_,add,S,size,hx,hy,cl⟩ := h
  have third : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
    by_contra! bad
    have sub : S ⊆ ({x,y} : Finset (Fin n)) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (bad z hz)
    have := Finset.card_le_card sub
    simp [size, xy] at this
  obtain ⟨z,hz,zx,zy⟩ := third
  have xz := (add x z).mp (cl x hx z hz zx.symm)
  have yz := (add y z).mp (cl y hy z hz zy.symm)
  have a : G.Adj x z := by simp [zx,zy] at xz; exact xz
  have b : G.Adj y z := by simp [zx,zy] at yz; exact yz
  rcases (add u v).mp e with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact old.reachable
  · exact a.reachable.trans b.reachable.symm
  · exact b.reachable.trans a.reachable.symm

lemma addTriangle {x y z : Fin n} (a : G.Adj x y) (b : G.Adj y z)
    (xz : x ≠ z) (missing : ¬ G.Adj x z) : fills 3 G (G ⊔ edge x z) := by
  have xy := a.ne
  have yz := b.ne
  refine ⟨x,z,xz,missing,?_,{x,y,z},by simp [xy,xz,yz],by simp,by simp,?_⟩
  · intro u v
    rw [sup_adj, edge_adj]
    grind
  · intro u hu v hv ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    have aa := a.symm
    have bb := b.symm
    rw [sup_adj, edge_adj]
    grind

lemma forward (h : ReflTransGen (fills 3) G H) : G ≤ H := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih =>
    obtain ⟨_,_,_,_,add,_⟩ := step
    exact le_trans ih (fun u v e => (add u v).mpr (.inl e))

lemma back (h : ReflTransGen (fills 3) G H) {x y} (e : H.Adj x y) : G.Reachable x y := by
  induction h generalizing x y with
  | refl => exact e.reachable
  | tail _ step ih =>
    have w := (reachable_iff_reflTransGen _ _).mp (stepBack step e)
    clear e
    induction w with
    | refl => exact .refl _
    | tail _ edge' prev => exact prev.trans (ih edge')

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn G
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  constructor
  · intro h
    constructor
    intro x y
    by_cases eq : x = y
    · subst y; exact .refl _
    exact back h ((top_adj x y).mpr eq)
  · intro conn
    let D := {H | ReflTransGen (fills 3) G H}
    obtain ⟨H,hH,maxH⟩ := (Set.toFinite D).exists_maximal (show D.Nonempty from ⟨G,.refl⟩)
    change ReflTransGen (fills 3) G H at hH
    have clique : ∀ x z, H.Reachable x z → x = z ∨ H.Adj x z := by
      intro x z hz
      rw [reachable_iff_reflTransGen] at hz
      induction hz with
      | refl => exact .inl rfl
      | @tail y z _ b ih =>
        rcases ih with rfl | a
        · exact .inr b
        by_cases xz : x = z
        · exact .inl xz
        right
        by_contra bad
        have small : H ⊔ edge x z ≤ H :=
          maxH (show H ⊔ edge x z ∈ D from hH.tail (addTriangle a b xz bad)) le_sup_left
        exact bad (small ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr
          ⟨.inl ⟨rfl,rfl⟩,xz⟩))))
    have eq : H = ⊤ := by
      apply top_unique
      intro x z e
      exact (clique x z ((conn.mono (forward hH)).preconnected x z)).resolve_left
        ((top_adj _ _).mp e)
    exact eq ▸ hH
