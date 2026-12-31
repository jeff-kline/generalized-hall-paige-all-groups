require "json"
s=File.binread("../data/CompleteDatabase").gsub(/\\\r?\n/,"")
tables={}
s.split("rec(").each do |r|
 g=r[/\bname := "([^"]+)"/,1];next unless %w[Ly HN Co1].include?(g)
 h=r[/sbgname := "([^"]+)"/,1]
 tables[[g,h]]=JSON.parse(r.split("mats := ")[1].split(" )")[0])
end
def check(b)
 raise "failed arithmetic or support" unless b
end
co=4157776806543360000
[
 ["Ly","3.McL.2",51765179004000000,5388768000,[15400,534600,1871100,7185024]],
 ["Co1","2^{1+8}_+.O8^+(2)",co,89181388800,[270,12600,34560,60480,491520,573440,2419200,4838400,12386304,25804800]],
 ["Co1","3.Suz.2",co,2690072985600,[5346,22880,405405,1111968]],
 ["Co1","3.Suz leq 3.Suz.2",co,1345036492800,[1,5346,5346,45760,405405,405405,2223936]],
 ["HN","2.HS.2",273030912000000,177408000,[1408,2200,5775,35200,123200,277200,354816,739200]]
].each do |g,h,size,order,r|
 a=tables.fetch([g,h])
 check(a.map{|m|m.first.sum}==[1]+r && size==order*(r.sum+1))
 puts "#{g} / #{h}"
 a.each_with_index do |v,i|
 next if i==0
 d=r[i-1];t=order/d
 check(v[i][0]==1&&d*t==order)
 check(v[i][i]>0) unless d==1
 puts "r #{d} s #{t} 2-part #{t&-t} common #{v[i][i]}"
 if g=="HN"||h.start_with?("2^")
 check(t%4==0 && (t%8==0 || (t/4).odd?))
 check(d%4==0||d==270||d==5775)
 end
 end
 if h=="3.Suz.2"
 check(a[4][4][4]==798520)
 check(r.map{|d|t=order/d;t&-t}.min>=512)
 end
 if h.include?("leq")
 [[2,3],[5,6]].each do |p,q|
 [p,q].repeated_permutation(3){|i,j,k|check(a[i][j][k]>0)}
 puts "all products on #{p},#{q} supported"
 end
 end
end
