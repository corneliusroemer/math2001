.. _exists:

Existence proofs
----------------

Example
~~~~~~~

This section covers the *existential quantifier*, the logical concept expressed in English as

   There exists ... such that ....

For example, here is a problem in which a hypothesis features an existential quantifier.

.. admonition:: Problem

   Let :math:`a` be a rational number, and suppose that there exists a rational number :math:`b`,
   such that :math:`a=b^2+1`.  Show that :math:`a>0`.

The hypothesis "there exists a rational number :math:`b`, such that :math:`a=b^2+1`" can be broken
down immediately to actually get our hands on the *witness* for the existential: a rational number
:math:`b` satisfying :math:`a=b^2+1` (there might be more than one, but this will just choose one
witness). Then we can do a regular calculational proof which involves the witness :math:`b`.

.. admonition:: Solution

   Let :math:`b` be a rational number such that :math:`a=b^2+1`. We have,

   .. math::

      a &=b^2+1\\
      &>0.

The logical symbol for an existential is :math:`\exists`.  In Lean, the tactic ``obtain`` is used to
break up an existential hypothesis into a witness and a hypothesis about that witness.  The syntax
is the same as the syntax for breaking apart an "and" (see :numref:`Section %s <and>`).

.. code-block:: lean

   example {a : ℚ} (h : ∃ b : ℚ, a = b ^ 2 + 1) : a > 0 := by
     obtain ⟨b, hb⟩ := h
     calc
       a = b ^ 2 + 1 := hb
       _ > 0 := by extra

In this problem, the goal view is initially

.. code-block:: lean

   a : ℚ
   h : ∃ b, a = b ^ 2 + 1
   ⊢ a > 0

After the use of the ``obtain`` tactic, the existential is broken apart, so the witness appears
separately on the variable list and can be accessed in the succeeding proof:

.. code-block:: lean

   a b : ℚ
   hb : a = b ^ 2 + 1
   ⊢ a > 0

.. _existential_hypothesis_2:

Example
~~~~~~~

Here's another problem with an existential hypothesis, "there exists a real number :math:`a`,
such that :math:`at<0`".  As before we break it apart and then follow earlier methods.

.. admonition:: Problem

   Let :math:`t` be a real number, and suppose that there exists a real number :math:`a`,
   such that :math:`at<0`.  Show that :math:`t\ne 0`.

.. admonition:: Solution

   By hypothesis there is a real number, call it :math:`x`, such that :math:`xt<0`. We consider separately the cases
   :math:`x\le 0` and :math:`0<x`.

   **Case 1** (:math:`x \le 0`):  We have :math:`0<(-x)t` and :math:`0 \le -x`, so we have that
   :math:`0 < t`, and so :math:`t\ne 0`.

   **Case 2** (:math:`0<x`):  We have that

   .. math::

      0&<-xt\\
      &=x(-t)

   and :math:`0 \le x`, so :math:`0 < -t`, so :math:`t<0`, so :math:`t\ne 0`.

Here is a partial solution in Lean (using ``obtain`` for the first step to break apart the
existential, and then again later to perform the case division). The case division comes from the
lemma ``le_or_gt``, which says that if :math:`s` and :math:`t` are real numbers then
either :math:`s \le t` or :math:`t < s`. Case 2 is missing; do that yourself.

.. code-block:: lean

   example {t : ℝ} (h : ∃ a : ℝ, a * t < 0) : t ≠ 0 := by
     obtain ⟨x, hxt⟩ := h
     have H := le_or_gt x 0
     obtain hx | hx := H
     · have hxt' : 0 < (-x) * t := by addarith [hxt]
       have hx' : 0 ≤ -x := by addarith [hx]
       cancel -x at hxt'
       apply ne_of_gt
       apply hxt'
     · sorry

.. _simple_existential:

Example
~~~~~~~

To prove a problem in which the goal has an existential, you need to provide a witness yourself, and
then verify that your proposed witness works.

.. admonition:: Problem

   Show that there exists an integer :math:`n`, such that :math:`12n=84`.

.. admonition:: Solution

   The integer :math:`7` has this property.  Indeed, :math:`12 \cdot 7=84`.

In Lean the tactic ``use`` is used to state what you have chosen as the witness.

.. code-block:: lean

   example : ∃ n : ℤ, 12 * n = 84 := by
     use 7
     numbers

In this problem, the goal was initially

.. code-block:: text

   ⊢ ∃ n : ℤ, 12 * n = 84

but after the tactic ``use 7`` the goal has changed to checking that the proposed witness, 7,
works.

.. code-block:: text

   ⊢ 12 * 7 = 84

This is what ``numbers`` checks.

Example
~~~~~~~

Often, it requires some creativity to come up with a witness for an existential goal.  The rest of
this section consists of practice coming up with witnesses.

.. admonition:: Problem

   Let :math:`x` be a real number.  Show that there exists a real number :math:`y`, such that
   :math:`y>x`.

.. admonition:: Solution

   The real number :math:`x + 1` has this property.  Indeed, :math:`x+1>x`.

.. code-block:: lean

   example (x : ℝ) : ∃ y : ℝ, y > x := by
     use x + 1
     extra

Example
~~~~~~~

.. admonition:: Problem

   Show that there exist integers :math:`m` and :math:`n`, such that
   :math:`m^2-n^2=11`.

.. admonition:: Solution

   We can take :math:`m=6`, :math:`n=5`.  Indeed,

   .. math::

      6^2-5^2&=36-25\\
      &=11.

.. code-block:: lean

   example : ∃ m n : ℤ, m ^ 2 - n ^ 2 = 11 := by
     sorry

Example
~~~~~~~

Sometimes you may wish to leave out the sentence "We can take ..." explicitly stating what the
witness is.  In this case you should be extra pedantic about verifying the desired properties
exactly in the form they are stated.

.. admonition:: Problem

   Let :math:`a` be an integer.  Show that there exist integers :math:`m` and :math:`n`, such that
   :math:`m^2-n^2=2a+1`.

.. admonition:: Solution

   .. math::

      (a+1)^2-a^2=2a+1.

In Lean, you still have to use ``use`` to state the witnesses.

.. code-block:: lean

   example (a : ℤ) : ∃ m n : ℤ, m ^ 2 - n ^ 2 = 2 * a + 1 := by
     sorry

.. _between:

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`p` and :math:`q` be real numbers, and suppose :math:`p<q`.  Show that there exists a
   real number :math:`x`, such that :math:`p<x<q`.

.. admonition:: Solution

   We will show that :math:`\frac{p+q}{2}` has this property. Indeed,

   .. math::

      p&=\frac{p+p}{2}\\
      &<\frac{p+q}{2},

   and

   .. math::

      \frac{p+q}{2} &<\frac{q+q}{2}\\
      &=q.

.. code-block:: lean

   example {p q : ℝ} (h : p < q) : ∃ x, p < x ∧ x < q := by
     sorry

Example
~~~~~~~

   I remember once going to see him [Ramanujan] when he was lying ill at Putney. I had ridden in taxi cab number
   1729 and remarked that the number seemed to me rather a dull one, and that I hoped it was not an
   unfavorable omen. "No," he replied, "it is a very interesting number; it is the smallest number
   expressible as the sum of two cubes in two different ways."

   -- G. H. Hardy, *Ramanujan: Twelve lectures on subjects suggested by his life and work*

.. admonition:: Problem

   Show that there exist natural numbers :math:`a`, :math:`b`, :math:`c` and :math:`d`, such that
   :math:`a^3+b^3=1729=c^3+d^3`, but :math:`a\ne c` and :math:`a\ne d`. [#]_

.. admonition:: Solution

   :math:`1^3+12^3=1729=9^3+10^3`, but :math:`1\ne 9` and :math:`1\ne 10`.

.. code-block:: lean

   example : ∃ a b c d : ℕ,
       a ^ 3 + b ^ 3 = 1729 ∧ c ^ 3 + d ^ 3 = 1729 ∧ a ≠ c ∧ a ≠ d := by
     use 1, 12, 9, 10
     constructor
     numbers
     constructor
     numbers
     constructor
     numbers
     numbers

Exercises
~~~~~~~~~

1. Show that there exists a rational number :math:`t`, such that :math:`t^2=1.69`.

   .. code-block:: lean

      example : ∃ t : ℚ, t ^ 2 = 1.69 := by
        sorry

2. Show that there exist integers :math:`m` and :math:`n`, such that :math:`m^2+n^2=85`.

   .. code-block:: lean

      example : ∃ m n : ℤ, m ^ 2 + n ^ 2 = 85 := by
        sorry

3. Show that there exists a real number :math:`x`, such that :math:`x<0` and :math:`x^2<1`.

   .. code-block:: lean

      example : ∃ x : ℝ, x < 0 ∧ x ^ 2 < 1 := by
        sorry

4. Show that there exist natural numbers :math:`a` and :math:`b`, such that :math:`2 ^ a = 5b+1`.

   .. code-block:: lean

      example : ∃ a b : ℕ, 2 ^ a = 5 * b + 1 := by
        sorry

5. Let :math:`x` be a rational number. Show that there exists a rational number :math:`y`, such
   that :math:`y^2>x`.

   .. code-block:: lean

      example (x : ℚ) : ∃ y : ℚ, y ^ 2 > x := by
        sorry

6. Let :math:`t` be a real number, and suppose that there exists a real number :math:`a`,
   such that :math:`at+1<a+t`.  Show that :math:`t\ne 1`.

   As in :numref:`Example %s <existential_hypothesis_2>`, the lemma ``le_or_gt`` can provide a
   useful case division.

   .. code-block:: lean

      example {t : ℝ} (h : ∃ a : ℝ, a * t + 1 < a + t) : t ≠ 1 := by
        sorry

7. Let :math:`m` be an integer, and suppose that there exists an integer :math:`a`,
   such that :math:`2a=m`.  Show that :math:`m\ne 5`.

   .. code-block:: lean

      example {m : ℤ} (h : ∃ a, 2 * a = m) : m ≠ 5 := by
        sorry

8. Let :math:`n` be an integer.
   Show that there exists an integer :math:`a`, such that :math:`2a^3 \ge na+7`.

   .. code-block:: lean

      example {n : ℤ} : ∃ a, 2 * a ^ 3 ≥ n * a + 7 := by
        sorry

9. Let :math:`a`, :math:`b` and :math:`c` be real numbers, and suppose that
   :math:`a\le b+c`, :math:`b\le a+c` and :math:`c\le a+b`.  Show that there exist nonnegative
   real numbers :math:`x`, :math:`y` and :math:`z` such that :math:`a=y+z`, :math:`b=x+z` and
   :math:`c=x+y`.

   .. code-block:: lean

      example {a b c : ℝ} (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b) :
          ∃ x y z, x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0 ∧ a = y + z ∧ b = x + z ∧ c = x + y := by
        sorry

.. rubric:: Footnotes

.. [#] Example adapted from Hammack,
   `Book of Proof <https://archive.org/details/book-of-proof-3rd-edition-2018-richard-hammack>`_, Section 7.3.
