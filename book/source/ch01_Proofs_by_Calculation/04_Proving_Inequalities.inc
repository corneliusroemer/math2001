.. _proving_inequalities:

Proving inequalities
--------------------

.. _1_4_1:

Example
~~~~~~~

Proofs by calculation are also well-suited to proving inequalities: that is, facts featuring an
:math:`<`, :math:`\le`, :math:`>` or :math:`\ge`.  Consider the following worked example:

.. admonition:: Problem

   Let :math:`x` and :math:`y` be integers, and suppose that
   :math:`x + 3 \le 2` and :math:`y + 2x\geq 3`.  Show that :math:`y>3`.

.. admonition:: Solution

   .. math::

      y&=(y+2x)-2x\\
      &\geq 3 - 2x\\
      &=9 - 2(x+3)\\
      &\geq 9 - 2 \cdot 2\\
      &> 3.

The goal was to show that :math:`y>3`,
and we established this by writing down a chain of inequalities,
which starts with the expression :math:`y` (top left) and ends with
:math:`3` (bottom right).  The proof, implicitly, has five steps:

1.
:math:`\underline{\text{Proof that }y=(y+2x)-2x}`: algebraic rearrangement.

2.
:math:`\underline{\text{Proof that }(y+2x)-2x\geq 3-2x}`: this uses the given fact that
:math:`y + 2x\geq 3` together with the general rule that an inequality is preserved under
subtraction (:math:`A\geq B` implies :math:`A-C\geq B-C`).

3.
:math:`\underline{\text{Proof that }3-2x=9-2(x+3)}`: algebraic rearrangement

4.
:math:`\underline{\text{Proof that }9-2(x+3)\geq 9-2\cdot 2}`: this uses the given fact that
:math:`x + 3 \le 2` together with the general rules that an inequality is preserved under
multiplication by a positive number (if :math:`C\geq 0` then :math:`A\geq B` implies
:math:`CA\geq CB`) and that an inequality is reversed when it is subtracted (:math:`A\geq B` implies
:math:`C-B\geq C-A`).

5.
:math:`\underline{\text{Proof that }9-2\cdot 2>3}`: this is a numeric fact which can be proved by
direct calculation and comparison.

Think carefully about steps 2 and 4.  They look very similar to the steps which, in
proofs-by-calculation of equalities, we have called "substitution steps" (in Lean, ``rw``).  For
example,

* step 2 looks like we are "substituting" the inequality :math:`y + 2x\geq 3` into the expression
  :math:`(y+2x)-2x` to get :math:`(y+2x)-2x\geq 3-2x`;
* step 4 looks like we are "substituting" the inequality :math:`x + 3 \le 2` into the expression
  :math:`9-2(x+3)` to get :math:`9-2(x+3)\geq 9-2\cdot 2`.

But they are not just straight substitutions; instead they are
using all the rules mentioned about  the preservation or reversal of inequalities under
subtraction, multiplication, etc.  There will be some situations when there is no relevant rule.
For example, from :math:`x \le y` you can in general conclude neither that
:math:`\sin x \le \sin y` nor that :math:`\sin x \ge \sin y`.

Also look closely at the *relation* indicated in each step. The first step features an :math:`=`,
the second a :math:`\geq`, the third a :math:`=`, the fourth a :math:`\geq`, and the last a
:math:`>`.  In each case this reflects the particular reasoning used to establish that step.  The
final result is a :math:`>`, since :math:`>` takes precedence, so to speak, over :math:`\geq` and
:math:`=` (and furthermore :math:`\geq` takes precedence over :math:`=`).  That is, if you know
that :math:`A\geq B` and :math:`B>C`, then they combine transitively to a :math:`>` relation:
:math:`A>C`.

Let's now solve the same problem in Lean.

* Algebraic rearrangement steps are justified with ``ring``, as before.
* "Substitution"-like steps are justified with a tactic ``rel`` indicating the
  inequality being "substituted" -- but note that if you try to use this in a situation when there
  is no rule about preservation/reversal of inequalities under the relevant operations,
  then it will fail.
* "Numeric facts" are justified with the tactic ``numbers``.  (This tactic can also justify
  "numeric facts" about equalities, like :math:`4^2+4\cdot 1=20`, for which we have previously
  used the ``ring`` tactic.)

.. code-block:: lean

   example {x y : ℤ} (hx : x + 3 ≤ 2) (hy : y + 2 * x ≥ 3) : y > 3 :=
     calc
       y = y + 2 * x - 2 * x := by ring
       _ ≥ 3 - 2 * x := by rel [hy]
       _ = 9 - 2 * (x + 3) := by ring
       _ ≥ 9 - 2 * 2 := by rel [hx]
       _ > 3 := by numbers

.. _1_4_2:

Example
~~~~~~~

Here's another worked example of a proof by calculation of an inequality.

.. admonition:: Problem

   Let :math:`r` and :math:`s` be rational numbers, and suppose that
   :math:`s+3\geq r` and :math:`s+r \leq 3`.  Show that :math:`r\leq 3`.

.. admonition:: Solution

   .. math::

      r&=\frac{(s+r)+r-s}{2}\\
      &\leq \frac{3+(s+3)-s}{2}\\
      &=3.

The goal was to show that :math:`r\leq 3`, and the proof, implicitly, has three steps:

1.
:math:`\underline{\text{Proof that }r=\frac{(s+r)+r-s}{2}}`: algebraic rearrangement.

2.
:math:`\underline{\text{Proof that }\frac{(s+r)+r-s}{2}\leq \frac{3+(s+3)-s}{2}}`: we are
"substituting" the given facts :math:`s+3\geq r` and :math:`s+r \leq 3`, using rules about the
preservation of inequalities under addition, and under division by positive numbers (and also,
implicitly, the fact that 2 is positive).

3.
:math:`\underline{\text{Proof that }\frac{3+(s+3)-s}{2}=3}`: algebraic rearrangement.

This time the first step features the relation :math:`=`, the second a :math:`\leq`, and the third
a :math:`=`, and the "net result" is the relation :math:`\leq`.

Exercise: Fill in the sorries in the following Lean solution to this problem.

.. code-block:: lean

   example {r s : ℚ} (h1 : s + 3 ≥ r) (h2 : s + r ≤ 3) : r ≤ 3 :=
     calc
       r = (s + r + r - s) / 2 := by sorry
       _ ≤ (3 + (s + 3) - s) / 2 := by sorry
       _ = 3 := by sorry

Example
~~~~~~~

.. _1_4_3:

One more similar problem:

.. admonition:: Problem

   Let :math:`x` and :math:`y` be real numbers and suppose that
   :math:`y\leq x+5` and :math:`x\leq -2`. Show that :math:`x+y<2`.

.. admonition:: Solution

   .. math::

      x + y &\leq x + (x + 5)\\
      &= 2x+5 \\
      &\leq 2\cdot -2 +5\\
      &< 2.

Exercise: Express the solution to this problem in Lean.

.. code-block:: lean

   example {x y : ℝ} (h1 : y ≤ x + 5) (h2 : x ≤ -2) : x + y < 2 :=
     sorry

.. _shorthand:

Example
~~~~~~~

In the following problem, note the use of shorthands such as :math:`0<A\leq 1`
and :math:`x,y\leq B` to express several related inequalities concisely.
You can look at the Lean statement which follows to see what these shorthands
mean more explicitly.

.. _1_4_5:

.. admonition:: Problem

   Let :math:`u, v, x, y, A` and :math:`B` be real numbers.
   Suppose we know that :math:`0<A\leq 1, B\geq 1, x,y\leq B, 0\leq u<A`
   and :math:`0\leq v<A`. Show that :math:`uy+vx+uv<3AB`.

.. admonition:: Solution

   .. math::

      uy+vx+uv&\leq uB+vB+uv\\
      &\leq AB+AB+Av\\
      &\leq AB+AB+1\cdot v\\
      &\leq AB+AB+Bv\\
      &<AB+AB+BA \vphantom{>}\\
      &=3AB.

In this calculation, the rules for preservation of inequalities under multiplication are used
repeatedly. For example, in the first step, :math:`uy+vx+uv\leq uB+vB+uv`, the given facts that
:math:`x\leq B` and :math:`y\leq B` are used, together with the rule that inequalities :math:`≤`
are preserved under multiplication with a nonnegative constant (here that constant is :math:`u`).
In the second step, :math:`uB+vB+uv\leq AB+AB+Av`, the given facts
:math:`u< A` and :math:`v< A` are multiplied by nonnegative constants :math:`B` and :math:`v`.

Importantly, it is generally acceptable to omit a formal proof of the nonnegativity of the
constants which you are multiplying by, if that proof is "obvious".  For example, in this case the
nonnegativity of :math:`B` comes from the given hypothesis that :math:`B\geq 1`.  The Lean tactic
``rel`` is also set up to infer these "obvious" proofs of positivity and nonnegativity.

Exercise: Fill in the sorries in the following Lean solution to this problem.  You will need to
determine which of the nine hypotheses is being used at each step.

.. code-block:: lean

   example {u v x y A B : ℝ} (h1 : 0 < A) (h2 : A ≤ 1) (h3 : 1 ≤ B) (h4 : x ≤ B)
       (h5 : y ≤ B) (h6 : 0 ≤ u) (h7 : 0 ≤ v) (h8 : u < A) (h9 : v < A) :
       u * y + v * x + u * v < 3 * A * B :=
     calc
       u * y + v * x + u * v
         ≤ u * B + v * B + u * v := by sorry
       _ ≤ A * B + A * B + A * v := by sorry
       _ ≤ A * B + A * B + 1 * v := by sorry
       _ ≤ A * B + A * B + B * v := by sorry
       _ < A * B + A * B + B * A := by sorry
       _ = 3 * A * B := by sorry

Example
~~~~~~~

Here is an example with a small subtlety.

.. admonition:: Problem

   Show that if :math:`t` is a real number and :math:`t\geq 10` then
   :math:`t^2-3t+17\geq 5`.

On seeing the hypothesis :math:`t\geq 10`, you might be tempted to "substitute" it directly into
the expression :math:`t^2-3t+17`.

.. image:: /_static/cross_1.4.png
   :width: 240px
   :align: center

This isn't a valid solution!  From :math:`t\geq 10` we can deduce :math:`t^2\geq 10^2` (there is a
general rule that squaring preserves an inequality of nonnegative numbers), and that
:math:`3t\geq 3\cdot 10` (by multiplying the inequality by a nonnegative constant).  But the second
inequality would be reversed under negation, :math:`-3t\leq -3\cdot 10`, so we are not able to make
a determination about the relative sizes of :math:`t^2-3t+17` and :math:`10^2-3\cdot 10+17`.

Here is a valid solution to this problem.  Instead of dropping down immediately from :math:`t^2` to
:math:`10^2`, we go down "halfway", to :math:`10t`. This can then counteract the :math:`-3t` term,
combining with it to give :math:`7t`, which has a positive rather than negative coefficient,
allowing for a valid further substitution of the given fact :math:`t\geq 10`.

.. admonition:: Solution

   .. math::

      t^2-3t+17&=t\cdot t-3t+17\\
      &\geq 10t-3t+17\\
      &=7t+17\\
      &\geq 7\cdot 10+17\\
      &\geq 5.

Exercise: Fill in the sorries in the following Lean solution to this problem.  Also try writing out
the incorrect solution in Lean, and check that Lean complains.

.. code-block:: lean

   example {t : ℚ} (ht : t ≥ 10) : t ^ 2 - 3 * t - 17 ≥ 5 :=
     calc
       t ^ 2 - 3 * t - 17
         = t * t - 3 * t - 17 := by sorry
       _ ≥ 10 * t - 3 * t - 17 := by sorry
       _ = 7 * t - 17 := by sorry
       _ ≥ 7 * 10 - 17 := by sorry
       _ ≥ 5 := by sorry

Example
~~~~~~~

Here's another problem where it would be easy to go wrong.

.. admonition:: Problem

   Let :math:`n\geq 5` be an integer.  Show that :math:`n ^ 2 > 2n + 11`.

Note that "let :math:`n\geq 5` be an integer" (as used in the problem above)
is a common shorthand for "let :math:`n` be an integer and suppose :math:`n\geq 5`."

Here's an incorrect "solution" to this problem by "substitution":

   .. math::

      n^2&\geq 5^2\\
      &> 2 \cdot 5+11\\
      &\leq 2n+11.

What's wrong?  Each individual deduction is valid:

* :math:`n^2\geq 5^2`
* :math:`5^2> 2 \cdot 5+11`
* :math:`2 \cdot 5+11\leq 2n+11`

but the sequence of signs :math:`\geq`, :math:`>`, :math:`\leq` cannot be combined transitively.
(If :math:`A>B` and :math:`B\leq C`, we can draw no conclusion about the relative sizes of
:math:`A` and :math:`C`.)

Here is a correct solution to the problem.  Again the trick is to be more delicate at the first
step, dropping down initially from :math:`n^2` only to :math:`5n`, rather than to :math:`5^2`.

.. admonition:: Solution

   .. math::

      n^2&=n\cdot n\\
      &\geq 5n\\
      &=2n+3n\\
      &\geq 2n + 3 \cdot 5\\
      &= 2n + 11 + 4\\
      &>2n+11.

Exercise: Express the solution to this problem in Lean.  Also try writing out
the incorrect solution in Lean, and check that Lean complains.

.. code-block:: lean

   example {n : ℤ} (hn : n ≥ 5) : n ^ 2 > 2 * n + 11 :=
     sorry

In fact, while writing up the correct solution, you probably had difficulty justifying the last
step.  Come back to that step after you have studied the next example.

.. _sq_nonneg:

Example
~~~~~~~

The next example features a new trick.

.. admonition:: Problem

   Let :math:`m` and :math:`n` be integers, and suppose that :math:`m ^ 2 + n \le 2`.
   Show that :math:`n \le 2`.

We solve this problem by seeing that squares are positive, so :math:`n` must be smaller than
:math:`m ^ 2 + n`. (Pedantically, "smaller than or equal to".)   So since we have an upper bound, 2,
for :math:`m ^ 2 + n`, this upper bound must also apply to the smaller number, :math:`n`.

.. admonition:: Solution

   .. math::

      n&\le m ^ 2 + n\\
      &\le 2.

Lean knows that squares are positive and can deal with this kind of argument silently.

.. code-block:: lean

   example {m n : ℤ} (h : m ^ 2 + n ≤ 2) : n ≤ 2 :=
     calc
       n ≤ m ^ 2 + n := by extra
       _ ≤ 2 := by rel [h]

Example
~~~~~~~

Exploiting that squares are nonnegative is a very common method for proving inequalities.  Here's
another example, where it requires some cleverness to come up with just the right square to add:
:math:`(x-y)^2`.

.. _1_4_8:

.. admonition:: Problem

   Let :math:`x` and :math:`y` be real numbers, and suppose that :math:`x ^ 2 + y ^ 2 \le 1`.
   Show that :math:`(x + y) ^ 2 < 3`.

.. admonition:: Solution

   .. math::

      (x + y) ^ 2 &\le (x + y) ^ 2 + (x - y) ^ 2\\
      &= 2 (x ^ 2 + y ^ 2)\\
      &\le 2 \cdot 1\\
      &< 3.

Exercise: Fill in the sorries in the following Lean solution to this problem.

.. code-block:: lean

   example {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : (x + y) ^ 2 < 3 :=
     calc
       (x + y) ^ 2 ≤ (x + y) ^ 2 + (x - y) ^ 2 := by sorry
       _ = 2 * (x ^ 2 + y ^ 2) := by sorry
       _ ≤ 2 * 1 := by sorry
       _ < 3 := by sorry

Example
~~~~~~~

And the same trick again ....

.. _1_4_4:

.. admonition:: Problem

   Let :math:`a` and :math:`b` be nonnegative rational numbers, and suppose that
   :math:`a+b\leq 8`.  Show that :math:`3ab+a \leq 7b+72`.

.. admonition:: Solution

   .. math::

      3ab+a&\leq 2b^2+a^2+(3ab+a)\\
      &=2(a+b)b+(a+b)a+a\\
      &\leq 2\cdot 8b+8a+a\\
      &=7b+9(a+b)\\
      &\leq 7b+9\cdot 8\\
      &=7b+72.

Exercise: Fill in the sorries in the following Lean solution to this problem.

.. code-block:: lean

   example {a b : ℚ} (h1 : a ≥ 0) (h2 : b ≥ 0) (h3 : a + b ≤ 8) :
       3 * a * b + a ≤ 7 * b + 72 :=
     calc
       3 * a * b + a
         ≤ 2 * b ^ 2 + a ^ 2 + (3 * a * b + a) := by sorry
       _ = 2 * ((a + b) * b) + (a + b) * a + a := by sorry
       _ ≤ 2 * (8 * b) + 8 * a + a := by sorry
       _ = 7 * b + 9 * (a + b) := by sorry
       _ ≤ 7 * b + 9 * 8 := by sorry
       _ = 7 * b + 72 := by sorry

Example
~~~~~~~

Finally, here's a particularly wild example [#]_ of the technique,  invoking the nonnegativity of
three separate squares: :math:`(a ^ 2 (b ^ 2 - c ^ 2)) ^ 2`, :math:`(b ^ 4 - c ^ 4) ^ 2`, and
:math:`(a ^ 2 b c - b ^ 2 c ^ 2) ^ 2`.

.. admonition:: Problem

   Let :math:`a`, :math:`b` and :math:`c` be real numbers.  Show that
   :math:`a ^ 2 (a ^ 6 + 8 b ^ 3 c ^ 3) ≤ (a ^ 4 + b ^ 4 + c ^ 4) ^ 2`.

.. admonition:: Solution

   .. math::

      &a ^ 2 (a ^ 6 + 8 b ^ 3 c ^ 3)\\
      &\le 2  (a ^ 2 (b ^ 2 - c ^ 2)) ^ 2 + (b ^ 4 - c ^ 4) ^ 2 +
            4(a ^ 2 b c - b ^ 2 c ^ 2) ^ 2 + a ^ 2 (a ^ 6 + 8 b ^ 3 c ^ 3) \\
      &=(a ^ 4 + b ^ 4 + c ^ 4) ^ 2.

.. code-block:: lean

   example {a b c : ℝ} :
       a ^ 2 * (a ^ 6 + 8 * b ^ 3 * c ^ 3) ≤ (a ^ 4 + b ^ 4 + c ^ 4) ^ 2 :=
     calc
       a ^ 2 * (a ^ 6 + 8 * b ^ 3 * c ^ 3)
         ≤ 2 * (a ^ 2 * (b ^ 2 - c ^ 2)) ^ 2 + (b ^ 4 - c ^ 4) ^ 2
             + 4 * (a ^ 2 * b * c - b ^ 2 * c ^ 2) ^ 2
             + a ^ 2 * (a ^ 6 + 8 * b ^ 3 * c ^ 3) := by extra
       _ = (a ^ 4 + b ^ 4 + c ^ 4) ^ 2 := by ring

Exercises
~~~~~~~~~

1. Let :math:`x` and :math:`y` be integers and suppose that
   :math:`x+3 \geq 2y` and :math:`1 \le y`.  Show that :math:`x \geq -1`.

   .. code-block:: lean

      example {x y : ℤ} (h1 : x + 3 ≥ 2 * y) (h2 : 1 ≤ y) : x ≥ -1 :=
        sorry

2. Let :math:`a` and :math:`b` be rational numbers and suppose that
   :math:`3 \leq a` and :math:`a+2b\geq 4`. Show that :math:`a+b\geq 3`.

   .. code-block:: lean

      example {a b : ℚ} (h1 : 3 ≤ a) (h2 : a + 2 * b ≥ 4) : a + b ≥ 3 :=
        sorry

3. Let :math:`x` be an integer, with :math:`x\geq 9`.  Show that
   :math:`x ^ 3 - 8x ^ 2 + 2x \geq 3`.

   .. code-block:: lean

      example {x : ℤ} (hx : x ≥ 9) : x ^ 3 - 8 * x ^ 2 + 2 * x ≥ 3 :=
        sorry

4. Let :math:`n\geq 10` be an integer. Show that
   :math:`n ^ 4 - 2 n ^ 2 > 3 n ^ 3`.

   .. code-block:: lean

      example {n : ℤ} (hn : n ≥ 10) : n ^ 4 - 2 * n ^ 2 > 3 * n ^ 3 :=
        sorry

5. Let :math:`n\geq 5` be an integer. Show that
   :math:`n ^ 2 - 2  n + 3 > 14`.

   .. code-block:: lean

      example {n : ℤ} (h1 : n ≥ 5) : n ^ 2 - 2 * n + 3 > 14 :=
        sorry

6. Let :math:`x` be a rational number. Show that
   :math:`x ^ 2 - 2  x \ge -1`.

   .. code-block:: lean

      example {x : ℚ} : x ^ 2 - 2 * x ≥ -1 :=
        sorry

7. Let :math:`a` and :math:`b` be real numbers.  Show that :math:`a ^ 2 + b ^ 2 \ge 2ab`.

   .. code-block:: lean

      example (a b : ℝ) : a ^ 2 + b ^ 2 ≥ 2 * a * b :=
        sorry

.. rubric:: Footnotes

.. [#] Adapted from `IMO 2001 <https://www.imo-official.org/year_info.aspx?year=2001>`_, problem 2.
