.. _euclid_lemma:

Gauss' and Euclid's lemmas
--------------------------

.. admonition:: Theorem (Gauss' lemma)

   Let :math:`a`, :math:`b` and :math:`d` be integers.  Suppose that :math:`ab` is a multiple of
   :math:`d` and :math:`\operatorname{gcd}(a,d)=1`.  Then :math:`b` is a multiple of :math:`d`.

This lemma is the "final form" of the argument we have carried out in special cases in
:numref:`Example %s <bezout_prob1>`, :numref:`Example %s <bezout_prob2>`, etc.  Like in those
special cases, the trick is to find a "Bézout identity" relating :math:`a` and :math:`d`: multiples
of  :math:`a` and :math:`d` which differ by 1.  In the special cases we could find such multiples
explicitly.  In the general situation the existence of such multiples is guaranteed by
:numref:`Example %s <bezout_gcd>`.

.. admonition:: Proof

   By :numref:`Example %s <bezout_gcd>` (Bézout's identity) there exist integers :math:`x` and
   :math:`y` such that :math:`xa + yd = \operatorname{gcd}(a, d)`.  Since :math:`ab` is a multiple of
   :math:`d`, there exists an integer :math:`z` such that :math:`ab=dz`.  We then have that

   .. math::

      b &= b \cdot 1\\
        &= b \cdot \operatorname{gcd}(a, d)\\
        &= b(xa + yd)\\
        &= x(ab) + byd\\
        &= x(dz) + byd\\
        &= d(xz + by),

   so :math:`b` is a multiple of :math:`d`.

.. code-block:: lean

   theorem gauss_lemma {d a b : ℤ} (h1 : d ∣ a * b) (h2 : gcd a d = 1) : d ∣ b := by
     obtain ⟨x, y, h⟩ := bezout a d
     obtain ⟨z, hz⟩ := h1
     use x * z + b * y
     calc b = b * 1 := by ring
       _ = b * gcd a d := by rw [h2]
       _ = b * (x * a + y * d) := by rw [h]
       _ = x * (a * b) + b * y * d := by ring
       _ = x * (d * z) + b * y * d := by rw [hz]
       _ = d * (x * z + b * y) := by ring

.. admonition:: Theorem (Euclid's lemma)

   Let :math:`a`, :math:`b` and :math:`p` be natural numbers, with :math:`p` prime.  Suppose that
   :math:`ab` is a multiple of :math:`p`.  Then either :math:`a` or :math:`b` is a multiple of
   :math:`p`.

This lemma `also dates back <https://en.wikipedia.org/wiki/Euclid%27s_lemma>`_ to Euclid's
*Elements*.

.. admonition:: Proof

   By :numref:`Example %s <gcd_nonneg>`, :math:`\operatorname{gcd}(a,p)\geq 0`, so
   :math:`\operatorname{gcd}(a,p)` (a priori an integer) can be considered as a natural number.  Let
   us call that natural number :math:`d`.  Then

   * by :numref:`Example %s <common_divisor>`, :math:`d\mid a` and :math:`d\mid p`;
   * (:math:`\star`) by Gauss' lemma, if :math:`p\mid ab` and :math:`d=1` then :math:`p \mid b`.

   A priori these divisibility statements are all statements about
   :math:`a`, :math:`b`, :math:`p` and :math:`d` considered as integers, but these are equivalent to
   the corresponding divisibility statements about natural numbers.

   We now begin the proof proper.  Since :math:`p` is prime and :math:`d\mid p`, either :math:`d=1`
   or :math:`d=p`.

   **Case 1** (:math:`d=1`):  Then by (:math:`\star`), :math:`p \mid b`.

   **Case 2** (:math:`d=p`):  Then since :math:`d\mid a`, :math:`p\mid a`.

To write this proof in Lean, we need some tricks to handle the interaction between integers and
natural numbers.  These will not be used again and it's fine not to read them very closely.

* When invoking lemmas about integers (``gcd_dvd_left``, ``gcd_dvd_right``, ``gauss_lemma``,
  ``gcd_nonneg``) on natural number inputs, we *cast* the natural number inputs to integers, like
  ``(a:ℤ)`` -- this is not always necessary but it avoids ambiguity.  (The casts then display in the
  infoview with arrows, as ``↑a``, etc.)
* Once we have the hypothesis ``0 ≤ gcd (a:ℤ) (p:ℤ)``, we can use the Lean tactic ``lift`` to
  introduce a natural number ``d`` whose cast to the integers is ``gcd (a:ℤ) (p:ℤ)``.
* Finally, we can run the tactic ``norm_cast`` on all our hypotheses, which converts statements
  about natural-numbers-cast-to-integers into the corresponding statements about natural numbers, if
  this is mathematically valid.  For example, ``↑d ∣ ↑a`` is converted to ``d ∣ a``.

.. code-block:: lean

   theorem euclid_lemma {a b p : ℕ} (hp : Prime p) (H : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
     -- write down everything we know about `gcd (a:ℤ) (p:ℤ)`
     have hap1 : gcd (a:ℤ) (p:ℤ) ∣ (a:ℤ) := gcd_dvd_left (a:ℤ) (p:ℤ)
     have hap2 : gcd (a:ℤ) (p:ℤ) ∣ (p:ℤ) := gcd_dvd_right (a:ℤ) (p:ℤ)
     have h_gauss : (p:ℤ) ∣ (a:ℤ) * (b:ℤ) → gcd (a:ℤ) (p:ℤ) = 1 → (p:ℤ) ∣ (b:ℤ) :=
       gauss_lemma
     have hgcd : 0 ≤ gcd (a:ℤ) (p:ℤ) := gcd_nonneg (a:ℤ) (p:ℤ)
     -- convert to `ℕ` facts
     lift gcd a p to ℕ using hgcd with d hd
     norm_cast at hap1 hap2 h_gauss
     -- actually prove the theorem
     dsimp [Prime] at hp
     obtain ⟨hp1, hp2⟩ := hp
     obtain hgcd_1 | hgcd_p : d = 1 ∨ d = p := hp2 d hap2
     · right
       apply h_gauss H hgcd_1
     · left
       rw [← hgcd_p]
       apply hap1

.. admonition:: Corollary

   Let :math:`a`, :math:`p` and :math:`k` be natural numbers, with :math:`p` prime and
   :math:`k\geq 1`. If :math:`a^k` is a multiple of :math:`p`, then :math:`a` is a multiple of
   :math:`p`.

.. admonition:: Proof

   We prove this by induction on :math:`k`, starting at 1.

   **Base case:** If :math:`a^1` is a multiple of :math:`p`, then since :math:`a^1=a`, we conclude
   that :math:`a` is a multiple of :math:`p`.

   **Inductive step:** Let :math:`t` be a natural number and suppose that if :math:`a^t` is a
   multiple of :math:`p` then :math:`a` is. (:math:`\star`)

   Now suppose that :math:`a^{t+1}` is a multiple of :math:`p`.  Since :math:`a^{t+1}=a\cdot a^t`,
   this means that :math:`a \cdot a^t` is a multiple of :math:`p`.

   Therefore, by Euclid's lemma, either :math:`a` is a multiple of :math:`p`, in which case we are
   done, or :math:`a^t` is a multiple of :math:`p`, in which case by the inductive hypothesis
   (:math:`\star`) we are done.

.. code-block:: lean

   theorem euclid_lemma_pow (a k p : ℕ) (hp : Prime p) (hk : 1 ≤ k) (H : p ∣ a ^ k) :
       p ∣ a := by
     induction_from_starting_point k, hk with t ht IH
     · have ha : a ^ 1 = a := by ring
       rw [ha] at H
       apply H
     have ha : a ^ (t + 1) = a * a ^ t := by ring
     rw [ha] at H
     have key : p ∣ a ∨ p ∣ a ^ t := euclid_lemma hp H
     obtain h1 | h2 := key
     · apply h1
     · apply IH
       apply h2
